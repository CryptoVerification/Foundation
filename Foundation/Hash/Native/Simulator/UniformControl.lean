module

public import Foundation.Hash.Native.Simulator.UniformLimits

/-!
# A stack controller independent of block width

One finite stack controller for every choice of widths.

The registers hold bit stacks, rows, or cursors into immutable row lists.
Push, pop, reading a head and retaining an existing cursor are constant
operations. A row consists of a fixed number of stack references. Space
is conservatively charged for every field even if cursors share tails.
The sole native image is the constant two-instruction hash invocation.
No transition takes a width, an input-dependent code image, a logical
table, or a precomputed message as an argument.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}

namespace Stack

abbrev BitsStack := List Bool

structure RawKey where
  target : BitsStack
  marker : Bool
  block : BitsStack

structure Row where
  key : RawKey
  value : BitsStack

abbrev Rows := List Row

structure Context where
  initial : BitsStack
  terminal : BitsStack
  key : RawKey

/-- The input stacks are forward. The private record fields are stored
last bit first, so that a freshly read field can be retained as is. -/
def keyBits (query : Key n κ) : RawKey :=
  ⟨query.1.toList.reverse, query.2.1, query.2.2.toList.reverse⟩

def rowBits (entry : Key n κ × Bits n) : Row := ⟨keyBits entry.1, entry.2.toList.reverse⟩
def rows (table : Table n κ) : Rows := table.map rowBits

def context (initial : Bits n) (terminal : Bits κ) (query : Key n κ) : Context :=
  ⟨initial.toList.reverse, terminal.toList.reverse, keyBits query⟩

/-- Continuations for the one-bit equality loop. -/
inductive Test
  | target (ctx : Context) (row : Row) (rest : Rows)
  | block (ctx : Context) (value : BitsStack) (rest : Rows)
  | terminal (ctx : Context)
  | initial (ctx : Context) (target : BitsStack) (fuel : Rows) (message : BitsStack)
  | previous (ctx : Context) (target : BitsStack) (fuel : Rows) (message : BitsStack)
      (key : RawKey) (rest : Rows)

inductive Command
  | digest (initial terminal pending iv target : BitsStack)
  | payload (terminal pending iv target : BitsStack) (marker : Bool) (suffix block : BitsStack)
  | lookup (ctx : Context) (cursor : Rows)
  | compare (k : Test) (left right : BitsStack) (equal : Bool)
  | search (ctx : Context) (target : BitsStack) (fuel : Rows) (message : BitsStack) (cursor : Rows)
  | prepend (ctx : Context) (previous : BitsStack) (fuel : Rows) (block message : BitsStack)
  | prepare (ctx : Context) (pending reversed : BitsStack)
  | write (ctx : Context) (pending : BitsStack) (output : Tape)
  | read (ctx : Context) (output : Tape) (reversed : BitsStack)
  | draw (ctx : Context) (timer reversed : BitsStack)
  | insert (ctx : Context) (reversed : BitsStack)
  | emit (reversed output : BitsStack)
  | done (output : BitsStack)

def checkInitial (ctx : Context) (target : BitsStack) (fuel : Rows)
    (message : BitsStack) : Command :=
  .compare (.initial ctx target fuel message) target ctx.initial true

/-- The countdown is a cursor into the original rows. A failed IV comparison
consumes a row from this independent cursor before a fresh predecessor scan. -/
def compared (table : Rows) (test : Test) (equal : Bool) : Command :=
  match test with
  | .target ctx row rest =>
      .compare (.block ctx row.value rest) ctx.key.block row.key.block equal
  | .block ctx value rest => if equal then .emit value [] else .lookup ctx rest
  | .terminal ctx =>
      if equal then checkInitial ctx ctx.key.target table [false]
      else .draw ctx ctx.initial []
  | .initial ctx target fuel message =>
      if equal then .prepare ctx message []
      else match fuel with
      | [] => .draw ctx ctx.initial []
      | _ :: tail => .search ctx target tail message table
  | .previous ctx target fuel message key rest =>
      if equal then .prepend ctx key.target fuel key.block (false :: message)
      else .search ctx target fuel message rest

inductive Runtime (State : Type)
  | work (state : State) (trace : History) (table : Rows) (command : Command)
  | call (table : Rows) (ctx : Context) (frame : Configuration State)

def begin (initial terminal : BitsStack) (table : Rows) (state : State) (trace : History)
    (request : BitsStack) : Runtime State :=
  .work state trace table (.digest initial terminal request [] [])

def boundary : Runtime State → Bool
  | .work _ _ _ (.done _) => true
  | _ => false

/-- Only the external raw-packet capability is supplied to the controller.
The same transition reads the public width witnesses and processes the
entire round, including all native transfer and response instructions. -/
noncomputable def tick (oracle : BitOracle State) : Runtime State → PMF (Runtime State)
  | .call table ctx frame =>
      if Reification.terminal frame.control then
        match frame.control with
        | .running machine => PMF.pure (.work frame.state frame.reverseTrace table
          (.read ctx machine.outputTape []))
        | _ => PMF.pure (.work frame.state frame.reverseTrace table (.done []))
      else (Reification.timedStep hashProgram oracle frame).map (.call table ctx)
  | .work state trace table cmd =>
      let go := fun next => PMF.pure (Runtime.work state trace table next)
      match cmd with
      | .digest (b :: iv) terminal (v :: rest) initial target =>
          go (.digest iv terminal rest (b :: initial) (v :: target))
      | .digest [] terminal (marker :: rest) initial target =>
          go (.payload terminal rest initial target marker [] [])
      | .digest _ _ [] _ _ => go (.done [])
      | .payload (b :: tail) (v :: rest) iv target marker suffix block =>
          go (.payload tail rest iv target marker (b :: suffix) (v :: block))
      | .payload [] [false] iv target marker suffix block =>
          go (.lookup ⟨iv, suffix, ⟨target, marker, block⟩⟩ table)
      | .payload .. => go (.done [])
      | .lookup ctx (row :: rest) =>
          go (.compare (.target ctx row rest) ctx.key.target row.key.target
            (ctx.key.marker == row.key.marker))
      | .lookup ctx [] =>
          go (.compare (.terminal ctx) ctx.key.block ctx.terminal ctx.key.marker)
      | .compare k (l :: left) (r :: right) equal =>
          go (.compare k left right (equal && l == r))
      | .compare k [] [] equal => go (compared table k equal)
      | .compare k _ _ _ => go (compared table k false)
      | .search ctx _ _ _ [] => go (.draw ctx ctx.initial [])
      | .search ctx target fuel message (row :: rest) =>
          go (.compare (.previous ctx target fuel message row.key rest) target row.value
            (!row.key.marker))
      | .prepend ctx previous fuel (b :: rest) message =>
          go (.prepend ctx previous fuel rest (true :: b :: message))
      | .prepend ctx previous fuel [] message =>
        go (checkInitial ctx previous fuel (true :: message))
      | .prepare ctx (b :: rest) acc => go (.prepare ctx rest (b :: acc))
      | .prepare ctx [] acc => go (.write ctx acc {})
      | .write ctx (b :: rest) output => go (.write ctx rest (push b output))
      | .write ctx [] output =>
          PMF.pure (.call table ctx (NativeCode.frame state trace { outputTape := output }))
      | .read ctx output acc =>
          match output.current with
          | some b => go (.read ctx (pop output) (b :: acc))
          | none => go (.insert ctx acc)
      | .draw ctx (_ :: timer) acc =>
          sampleBit.map fun bit => .work state trace table (.draw ctx timer (bit :: acc))
      | .draw ctx [] acc => go (.insert ctx acc)
      | .insert ctx rev => PMF.pure (.work state trace (⟨ctx.key, rev⟩ :: table) (.emit rev []))
      | .emit (b :: rest) acc => go (.emit rest (b :: acc))
      | .emit [] acc => go (.done acc)
      | .done value => go (.done value)

theorem absorbing (oracle : BitOracle State) (runtime : Runtime State)
    (h : boundary runtime = true) :
    tick oracle runtime = PMF.pure runtime := by
  cases runtime with
  | call => cases h
  | work _ _ _ cmd => cases cmd <;> first | cases h; rfl | cases h

def encodeFinal (trace : History) (reply : Reply n κ State) : Runtime State :=
  .work reply.state (reply.calls.reverse.map encodePair ++ trace) (rows reply.table)
    (.done reply.value.toList)

def readBits (width : Nat) (rev : BitsStack) : Bits width :=
  ((fixedBits width).decode rev.reverse).getD (fun _ => false)

def readRow (n κ : Nat) (row : Row) : Key n κ × Bits n :=
  ((readBits n row.key.target, row.key.marker, readBits κ row.key.block), readBits n row.value)

/-- Logical observation of a stopped machine. It reads the actual saved
rows and actual new calls, without the pre-round table or the input key. -/
def observe (n κ : Nat) (prior : History) : Runtime State → Reply n κ State
  | .work state trace table cmd =>
      { table := table.map (readRow n κ), state := state,
        calls := (trace.reverse.drop prior.length).filterMap (decodePair n κ),
        value := match cmd with
        | .done output => ((fixedBits n).decode output).getD (fun _ => false)
        | _ => fun _ => false }
  | .call _ _ frame => ⟨[], frame.state, [], fun _ => false⟩

theorem readRow_rowBits (pair : Key n κ × Bits n) : readRow n κ (rowBits pair) = pair := by
  simp [rowBits, keyBits, readRow, readBits, decode_value]

theorem observe_final (trace : History) (reply : Reply n κ State) :
    observe n κ trace (encodeFinal trace reply) = reply := by
  have hp : (trace.reverse ++ reply.calls.map encodePair).drop trace.length =
    reply.calls.map encodePair := by
    simpa only [List.length_reverse] using
      (List.drop_left (l₁ := trace.reverse) (l₂ := reply.calls.map encodePair))
  have ht (t : Table n κ) : (rows t).map (readRow n κ) = t := by
    unfold rows
    rw [List.map_map]
    simp [Function.comp_def, readRow_rowBits]
  have hc (calls : List (Call n κ)) : (calls.map encodePair).filterMap
    (decodePair n κ) = calls := by
    induction calls with
    | nil => rfl
    | cons call calls ih =>
        rw [List.map_cons, List.filterMap_cons, decode_encode_pair]
        simp only [ih]
  simp only [observe, encodeFinal, ht, List.reverse_append, ← List.map_reverse,
    List.reverse_reverse,
    hp, hc, decode_value, Option.getD_some]

end Stack
end Foundation.Hash.Native.SimulatorUniform
