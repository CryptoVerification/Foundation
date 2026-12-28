module

public import Foundation.Hash.Native.Simulator.IdealLookup
public import Foundation.Hash.Native.Simulator.TerminalHashCall

/-!
# Finite control of the ideal service

Finite control for the fixed-width ideal service.

Each native stage is a finite program interpreted by `Reification.timedStep`.
Between them, the deterministic control reads or writes one cell at a time.
Lists below are stacks, with no traversal or table operations in a step.
Only public widths select the validation counter, dispatch address, and
program images. An external query is the key followed by a false sentinel.
Invalid external packets return the empty packet and the original frame.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type*}

inductive Segment
  | lookup | guard | reconstruct | hash | draw | insert

def image (initial : Bits n) (terminal : Bits κ) : Segment → Code
  | .lookup => lookupProgram n κ
  | .guard => guardProgram n terminal
  | .reconstruct => SimulatorReconstruct.code initial κ
  | .hash => hashProgram
  | .draw => SimulatorFreshResponse.code n κ
  | .insert => SimulatorRememberResponse.code n κ

/-- The only segment that can invoke an external capability is `hash`. -/
theorem native_except_hash (initial : Bits n) (terminal : Bits κ) (segment : Segment)
    (h : segment ≠ .hash) :
    ∀ op ∈ image initial terminal segment, ∃ native, op = .native native := by
  have hh : ∀ op ∈ ([.native .halt] : Code), ∃ native, op = .native native := by
    intro op hm
    exact ⟨_, by simpa using hm⟩
  cases segment with
  | lookup => exact lookupProgram_native _ _
  | guard =>
      apply SimulatorTerminalFuel.code_native
      · exact SimulatorKeyProtect.code_native _ _ _ hh
      · exact OutputSeekFlag.code_native _ hh
  | reconstruct => exact SimulatorReconstruct.code_native _ _
  | hash => exact False.elim (h rfl)
  | draw => exact SimulatorFreshResponse.code_native _ _
  | insert => exact SimulatorRememberResponse.code_native _ _

inductive Destination
  | query | target | request

inductive Action
  | collect (dest : Destination)
  | build (dest : Destination)
  | rewind (called : Bool)
  | recover (called : Bool)
  | skip (called : Bool)
  | appendValue
  | emit
  | reversePacket

inductive Control (State : Type*)
  | start (saved : Configuration State) (request : List Bool)
  | validate (saved : Configuration State) (pending reversed : List Bool) (remaining : Nat)
  | run (segment : Segment) (frame : Configuration State)
  | move (action : Action) (state : State) (trace : History) (input output : Tape)
      (pending reversed : List Bool)
  | returned (saved : Configuration State) (packet : List Bool)

def beginRound (saved : Configuration State) (request : List Bool) : Control State :=
  .start saved request

def ready : Control State → Option (Configuration State × List Bool)
  | .returned saved packet => some (saved, packet)
  | _ => none

def boundary : Control State → Bool := fun c => (ready c).isSome

/-- Private storage at the boundary of each round. No table encoding is
executed by the controller. This describes the input tape in the theorem. -/
def saved (state : State) (trace : History) (table : Table n κ) : Configuration State :=
  NativeCode.frame state trace { inputTape := Tape.ofBits (SimulatorLookup.tableBits table) }

def rawQuery (query : Key n κ) : List Bool := compressionPacket query ++ [false]

def emitStart (state : State) (trace : History) (input output : Tape) : Control State :=
  .move .emit state trace input output [] []

def pop (t : Tape) : Tape := FixedWidthCopy.frontier t.left t.right
def push (bit : Bool) (t : Tape) : Tape :=
  { left := t.left, current := some bit, right := t.current :: t.right }

def seed : Destination → Tape
  | .query => { current := some false }
  | .target => { left := [none], right := [some false] }
  | .request => {}

def launch (n κ : Nat) (dest : Destination) (state : State) (trace : History)
    (input output : Tape) : Control State :=
  match dest with
  | .query => .run .lookup (NativeCode.frame state trace
      { pc := SimulatorLookup.headerPc n κ, inputTape := input, outputTape := output })
  | .target =>
    .run .reconstruct (NativeCode.frame state trace { inputTape := input, outputTape := output })
  | .request =>
    .run .hash (NativeCode.frame state trace { inputTape := input, outputTape := output })

/-- Consume exactly the public width and require one final false bit. -/
def validateStep (frame : Configuration State) (pending reversed : List Bool) (remaining : Nat) :
    Control State :=
  match remaining, pending with
  | k + 1, bit :: rest => .validate frame rest (bit :: reversed) k
  | 0, [false] =>
      match frame.control with
      | .running machine => .move (.build .query) frame.state frame.reverseTrace
          machine.inputTape (seed .query) reversed []
      | _ => .returned frame []
  | _, _ => .returned frame []

def moveStep (n κ : Nat) (action : Action) (state : State) (trace : History)
    (input output : Tape) (pending reversed : List Bool) : Control State :=
  match action with
  | .collect dest =>
      match output.current with
      | some bit => .move action state trace input (pop output) [] (bit :: reversed)
      | none => .move (.build dest) state trace input (seed dest) reversed []
  | .build dest =>
      match pending with
      | bit :: rest => .move action state trace input (push bit output) rest []
      | [] => launch n κ dest state trace input output
  | .rewind called =>
      match input.left with
      | _ :: _ => .move action state trace input.moveLeft output [] []
      | [] => .move (.recover called) state trace (pop input) output [] []
  | .recover called =>
      match input.current with
      | some bit =>
        .move action state trace (pop input) { output with left := some bit :: output.left } [] []
      | none => .move (.skip called) state trace (pop input) output [] []
  | .skip called =>
      match input.current with
      | some _ => .move action state trace (pop input) output [] []
      | none =>
          if called then .move .appendValue state trace (pop input) output [] []
          else .run .draw (NativeCode.frame state trace
            { inputTape := { pop input with left := [none] }, outputTape := output })
  | .appendValue =>
      match output.current with
      | some _ => .move action state trace input output.moveRight [] []
      | none =>
        .run .insert (NativeCode.frame state trace { inputTape := input, outputTape := output })
  | .emit =>
      match output.current with
      | some bit => .move action state trace input (pop output) [] (bit :: reversed)
      | none => .move .reversePacket state trace input {} reversed []
  | .reversePacket =>
      match pending with
      | bit :: rest => .move action state trace input {} rest (bit :: reversed)
      | [] => .returned (NativeCode.frame state trace { inputTape := input }) reversed

/-- The two lookup exits and the two guard exits are distinguished by the
adjacent output cell. A full compression key always includes a marker bit. -/
def handoff (segment : Segment) (frame : Configuration State) : Control State :=
  match frame.control with
  | .running machine =>
      let input := machine.inputTape
      let output := machine.outputTape
      let state := frame.state
      let trace := frame.reverseTrace
      match segment with
      | .lookup =>
          if output.left.headD none = none then
            emitStart state trace { input with left := [] } output
          else .run .guard (NativeCode.frame state trace
            { inputTape := input, outputTape := output })
      | .guard =>
          if output.left.headD none = none then .move (.collect .target) state
            trace input output [] []
          else .run .draw (NativeCode.frame state trace { inputTape := input, outputTape :=
              { left := output.left } })
      | .reconstruct =>
          if output.current = some true then .move (.collect .request) state trace
            input (pop output) [] []
          else .move (.rewind false) state trace input {} [] []
      | .hash => .move (.rewind true) state trace input output [] []
      | .draw | .insert => emitStart state trace input output
  | _ => .returned frame []

noncomputable def step (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State) :
    Control State → PMF (Control State)
  | .start frame request => PMF.pure (.validate frame request [] (n + κ + 1))
  | .validate frame pending reversed remaining =>
    PMF.pure (validateStep frame pending reversed remaining)
  | .run segment frame =>
      if Reification.terminal frame.control then PMF.pure (handoff segment frame)
      else (Reification.timedStep (image initial terminal segment)
        (bitOracle ideal) frame).map (.run segment)
  | .move action state trace input output pending reversed =>
      PMF.pure (moveStep n κ action state trace input output pending reversed)
  | .returned frame packet => PMF.pure (.returned frame packet)

theorem step_active (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (segment : Segment) (frame : Configuration State)
      (active : Reification.terminal frame.control = false) :
    step initial terminal ideal (.run segment frame) =
      (Reification.timedStep (image initial terminal segment) (bitOracle ideal) frame).map
        (.run segment) := by
  simp [step, active]

theorem step_halted (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (segment : Segment) (frame : Configuration State)
      (stopped : Reification.terminal frame.control = true) :
    step initial terminal ideal (.run segment frame) = PMF.pure (handoff segment frame) := by
  simp [step, stopped]

theorem absorbing (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (c : Control State) (h : boundary c = true) :
    step initial terminal ideal c = PMF.pure c := by
  cases c <;> simp_all [boundary, ready, step]

end Foundation.Hash.Native.SimulatorIdealService
