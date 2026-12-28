module

public import Foundation.Oracle.Composition
public import Foundation.Oracle.StructuredCodeStorage

import all Mathlib.Tactic.DeriveEncodable

/-!
# Linking a fixed caller to a service

A fixed interactive caller with a linked service. The address space of
the caller is unchanged, including out-of-range jumps. The last ROM slot is
a separate service vector and cannot be jumped to by the caller. At a call
the ordinary interactive controller first copies and reverses the request.
Only an awaiting packet is dispatched. Delivery re-enters its original
loader. The leading packet bit distinguishes a query from final submission.

A service reports time and peak storage for the work executed between
dispatch and delivery. These numbers are observations of the execution,
never inputs to the compiler or to a caller instruction.
-/

@[expose] public section

open scoped Machine.Encoding

namespace CryptoOracle.Interactive.ServiceCompiler
open Foundation.Probability

abbrev Buffer := List Bool
abbrev Frame := Configuration Unit

/-- A finite service vector in the last slot of the emitted ROM. -/
inductive Vector where
  | forward
  | simulate
  deriving DecidableEq, Repr

derive_encodable Vector

def opcode : Vector → Instruction
  | .forward => .native .halt
  | .simulate => .call

def compiler (v : Vector) : Compiler := .suffix [opcode v]

def link (v : Vector) (caller : Code) : Code := (compiler v).run caller

def load (image : Code) : Option (Vector × Code) :=
  match image.getLast? with
  | some .call => some (.simulate, image.dropLast)
  | some (.native .halt) => some (.forward, image.dropLast)
  | _ => none

@[simp] theorem load_link (v : Vector) (caller : Code) :
    load (link v caller) = some (v, caller) := by
  cases v <;> simp [load, link, compiler, Compiler.run, opcode]

theorem link_length (v : Vector) (caller : Code) :
    (link v caller).length = caller.length + 1 := by
  simp [link, compiler, Compiler.run]

theorem link_injective (v : Vector) : Function.Injective (link v) := by
  intro a b e
  simpa using congrArg load e

/-- In particular a jump past the original caller cannot reach a new
call instruction. The complete transition includes all transfer phases. -/
theorem fetch (v : Vector) (caller : Code) (c : Frame) :
    (load (link v caller)).map (fun image => transition image.2 c) =
      some (transition caller c) := by simp

def encoded (caller : Code) : Nat := (StructuredCodeStorage.codeEncoding.encode caller).length

def localSize (c : Frame) : Nat :=
  ((ConfigurationEncoding.frame Machine.FiniteBitEncoding.unit).encode c).length

def resume (c : Frame) (machine : Machine.Configuration) (raw response : Buffer) : Frame :=
  ⟨(), .loading machine response {}, (false :: raw, response) :: c.reverseTrace⟩

structure Codec (Q R A : Type) where
  query : Q → Buffer
  response : R → Buffer
  answer : A → Buffer

variable {Q R A S U V : Type}

/-- Source-side realization. There is no service, target law, table or
target budget in this predicate. Silent and random steps are steps of the
original interactive machine. All response branches use the same code. -/
inductive Implements (wire : Codec Q R A) (code : Code) (space : Nat) :
    Nat → Frame → Program Q R A → Prop where
  | submit {fuel c m a} (room : localSize c ≤ space)
      (ready : transition code c = .oracleCall m (true :: wire.answer a)) :
      Implements wire code space (fuel + 1) c (.done a)
  | localStep {fuel c d p} (room : localSize c ≤ space)
      (step : transition code c = .deterministic d)
      (tail : Implements wire code space fuel d p) :
      Implements wire code space (fuel + 1) c p
  | coin {fuel c zero one k} (room : localSize c ≤ space)
      (step : transition code c = .random zero one)
      (tail : ∀ b : Bool, Implements wire code space fuel (if b then one else zero) (k b)) :
      Implements wire code space (fuel + 1) c (.coin k)
  | query {fuel c m q k} (room : localSize c ≤ space)
      (ready : transition code c = .oracleCall m (false :: wire.query q))
      (tail : ∀ r, Implements wire code space fuel
        (resume c m (wire.query q) (wire.response r)) (k r)) :
      Implements wire code space (fuel + 1) c (.query q k)

/-- Erasing the silent machine transitions gives a worst-case query bound. -/
theorem Implements.queries {wire : Codec Q R A} {code : Code} {space fuel : Nat}
    {c : Frame} {p : Program Q R A} (h : Implements wire code space fuel c p) :
    p.BoundedQueries fuel := by
  induction h with
  | submit => exact .done _ _
  | localStep _ _ _ ih => exact ih.mono (Nat.le_succ _)
  | coin _ _ _ ih => exact .coin _ _ (fun b => (ih b).mono (Nat.le_succ _))
  | query _ _ _ ih => exact .query _ _ _ ih

/-- A service reply includes the private state, each lower call made in
this round, and the measured work up to delivery. -/
structure Reply (S U V : Type) where
  state : S
  response : Buffer
  calls : List (U × V)
  time : Nat
  peak : Nat

abbrev Handler (S U V : Type) := S → Buffer → PMF (Reply S U V)

structure Observation (S U V : Type) where
  answer : Buffer
  state : S
  rounds : List ((Buffer × Buffer) × List (U × V))

structure Finish (S U V : Type) extends Observation S U V where
  time : Nat
  peak : Nat

/-- Fold measurements over all caller frames. The saved caller remains
live for the whole service, so the two storage terms are added. -/
def charge (c : Frame) (size : Nat) (f : Finish S U V) : Finish S U V :=
  { f with time := f.time + 1, peak := max (localSize c + size) f.peak }

def record (c : Frame) (raw : Buffer) (reply : Reply S U V) (f : Finish S U V) :
    Finish S U V :=
  { f with rounds := ((raw, reply.response), reply.calls) :: f.rounds,
           time := reply.time + f.time + 1, peak := max (localSize c + reply.peak) f.peak }

/-- Fuel counts caller transitions only. The elapsed measurement charges
the actual service duration in addition, with no charge for unused fuel.
The external challenger verifies the single submitted packet. -/
noncomputable def execute (code : Code) (size : S → Nat) (h : Handler S U V) :
    Nat → Frame → S → PMF (Option (Finish S U V))
  | 0, _, _ => PMF.pure none
  | fuel + 1, c, s =>
    match transition code c with
    | .deterministic d =>
        (execute code size h fuel d s).map (Option.map (charge c (size s)))
    | .random zero one =>
        sampleBit.bind fun bit =>
          (execute code size h fuel (if bit then one else zero) s).map
            (Option.map (charge c (size s)))
    | .oracleCall _ [] => PMF.pure none
    | .oracleCall _ (true :: answer) =>
        PMF.pure (some ⟨⟨answer, s, []⟩, 1, localSize c + size s⟩)
    | .oracleCall m (false :: raw) =>
        (h s raw).bind fun reply =>
          (execute code size h fuel (resume c m raw reply.response) reply.state).map
            (Option.map (record c raw reply))

noncomputable def run (image : Code) (size : S → Nat) (handlers : Vector → Handler S U V)
    (fuel : Nat) (input : Buffer) (s : S) : PMF (Option (Finish S U V)) :=
  match load image with
  | none => PMF.pure none
  | some (v, code) => execute code size (handlers v) fuel (.initial () input) s

theorem run_link (v : Vector) (code : Code) (size : S → Nat) (handlers : Vector → Handler S U V)
    (fuel : Nat) (input : Buffer) (s : S) :
    run (link v code) size handlers fuel input s =
      execute code size (handlers v) fuel (.initial () input) s := by
  simp [run]

end CryptoOracle.Interactive.ServiceCompiler
