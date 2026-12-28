module

public import Foundation.Hash.Native.Simulator.IdealControl

/-!
# Timing the transfers in the ideal controller

Exact durations of the controller's deterministic transfers. None of
the lists in the conclusions are manufactured by a host-side transition.
They are obtained by induction over a stack or a tape region.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (state : State) (trace : History)
local notation "runFor" => TimedExecution.eval (step initial terminal ideal)

theorem build_run (dest : Destination) (input output : Tape) (bits : List Bool) :
    runFor (bits.length + 1) (.move (.build dest) state trace input output bits []) =
      PMF.pure (launch n κ dest state trace input
        (FixedWidthCopy.frontier output.left (bits.reverse.map some ++
              output.current :: output.right))) := by
  induction bits generalizing output with
  | nil =>
      cases output
      simp [TimedExecution.eval, step, moveStep, FixedWidthCopy.frontier, Tape.ofCells]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (Control.move (.build dest) state trace input
          (push bit output) bits [])).bind _ = _
      rw [PMF.pure_bind, ih]
      simp [push, List.reverse_cons, List.append_assoc]

theorem collect_run (dest : Destination) (input : Tape) (left : List (Option Bool))
    (bits : List Bool) (rest : List (Option Bool)) (reversed : List Bool)
    (h : rest.headD none = none) :
    runFor (bits.length + 1) (.move (.collect dest) state trace input
        (FixedWidthCopy.frontier left (bits.map some ++ rest)) [] reversed) =
      PMF.pure (.move (.build dest) state trace input (seed dest)
        (bits.reverse ++ reversed) []) := by
  induction bits generalizing reversed with
  | nil =>
      simp at h
      simp [TimedExecution.eval, step, moveStep, FixedWidthCopy.frontier, Tape.ofCells, h]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (Control.move (.collect dest) state trace input
        (FixedWidthCopy.frontier left (bits.map some ++ rest)) [] (bit :: reversed))).bind _ = _
      rw [PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem transfer_run (dest : Destination) (input : Tape) (left : List (Option Bool))
    (bits : List Bool) (rest : List (Option Bool)) (h : rest.headD none = none) :
    runFor (2 * bits.length + 2) (.move (.collect dest) state trace input
        (FixedWidthCopy.frontier left (bits.map some ++ rest)) [] []) =
      PMF.pure (launch n κ dest state trace input (FixedWidthCopy.frontier (seed dest).left
        (bits.map some ++ (seed dest).current :: (seed dest).right))) := by
  rw [show 2 * bits.length + 2 = (bits.length + 1) + (bits.reverse.length + 1)
      by rw [List.length_reverse]; omega, eval_add,
    collect_run initial terminal ideal state trace dest input left bits rest [] h,
    PMF.pure_bind, List.append_nil, build_run, List.reverse_reverse]

theorem emit_run (input : Tape) (left : List (Option Bool)) (bits reversed : List Bool) :
    runFor (bits.length + 1) (.move .emit state trace input
        (FixedWidthCopy.frontier left (bits.map some ++ [none])) [] reversed) =
      PMF.pure (.move .reversePacket state trace input {} (bits.reverse ++ reversed) []) := by
  induction bits generalizing reversed with
  | nil => simp [TimedExecution.eval, step, moveStep, FixedWidthCopy.frontier, Tape.ofCells]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (Control.move .emit state trace input
        (FixedWidthCopy.frontier left (bits.map some ++ [none])) [] (bit :: reversed))).bind _ = _
      rw [PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem reverse_run (input : Tape) (bits reversed : List Bool) :
    runFor (bits.length + 1) (.move .reversePacket state trace input {} bits reversed) =
      PMF.pure (.returned (NativeCode.frame state trace { inputTape := input })
        (bits.reverse ++ reversed)) := by
  induction bits generalizing reversed with
  | nil => simp [TimedExecution.eval, step, moveStep]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (Control.move .reversePacket state trace input {} bits
          (bit :: reversed))).bind _ = _
      rw [PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem export_run (input : Tape) (left : List (Option Bool)) (bits : List Bool) :
    runFor (2 * bits.length + 2) (emitStart state trace input
        (FixedWidthCopy.frontier left (bits.map some ++ [none]))) =
      PMF.pure (.returned (NativeCode.frame state trace { inputTape := input }) bits) := by
  rw [show 2 * bits.length + 2 = (bits.length + 1) + (bits.reverse.length + 1)
      by rw [List.length_reverse]; omega, eval_add, emitStart, emit_run,
    PMF.pure_bind, List.append_nil, reverse_run, List.reverse_reverse, List.append_nil]

theorem rewind_run (called : Bool) (input output : Tape) :
    runFor input.left.length (.move (.rewind called) state trace input output [] []) =
      PMF.pure (.move (.rewind called) state trace
        (FixedWidthCopy.frontier [] (SimulatorReconstruct.tapeContent input)) output [] []) := by
  rcases input with ⟨left, current, right⟩
  induction left generalizing current right with
  | nil => rfl
  | cons cell left ih =>
      change runFor (left.length + 1) _ = _
      rw [TimedExecution.eval]
      change (PMF.pure (Control.move (.rewind called) state trace
        ⟨left, cell, current :: right⟩ output [] [])).bind _ = _
      rw [PMF.pure_bind, ih]
      simp [SimulatorReconstruct.tapeContent, List.reverse_cons, List.append_assoc]

theorem recover_run (called : Bool) (key : List Bool) (rest : List (Option Bool)) (output : Tape) :
    runFor (key.length + 1) (.move (.recover called) state trace
        (FixedWidthCopy.frontier [] (key.map some ++ none :: rest)) output [] []) =
      PMF.pure (.move (.skip called) state trace (FixedWidthCopy.frontier [] rest)
        { output with left := key.reverse.map some ++ output.left } [] []) := by
  induction key generalizing output with
  | nil => simp [TimedExecution.eval, step, moveStep, FixedWidthCopy.frontier, Tape.ofCells, pop]
  | cons bit key ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (Control.move (.recover called) state trace
        (FixedWidthCopy.frontier [] (key.map some ++ none :: rest))
        { output with left := some bit :: output.left } [] [])).bind _ = _
      rw [PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem skip_run (called : Bool) (counter : List Bool) (rest : List (Option Bool)) (output : Tape) :
    runFor counter.length (.move (.skip called) state trace
        (FixedWidthCopy.frontier [] (counter.map some ++ none :: rest)) output [] []) =
      PMF.pure (.move (.skip called) state trace { right := rest } output [] []) := by
  induction counter with
  | nil => rfl
  | cons bit counter ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (Control.move (.skip called) state trace
        (FixedWidthCopy.frontier [] (counter.map some ++ none :: rest)) output [] [])).bind _ = _
      rw [PMF.pure_bind, ih]

theorem append_run (input : Tape) (left : List (Option Bool)) (bits : List Bool) :
    runFor (bits.length + 1) (.move .appendValue state trace input
        (FixedWidthCopy.frontier left (bits.map some ++ [none])) [] []) =
      PMF.pure (.run .insert (NativeCode.frame state trace
        { inputTape := input, outputTape := { left := bits.reverse.map some ++ left } })) := by
  induction bits generalizing left with
  | nil => simp [TimedExecution.eval, step, moveStep, FixedWidthCopy.frontier, Tape.ofCells]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (Control.move .appendValue state trace input
        (FixedWidthCopy.frontier left (some bit :: (bits.map some ++ [none]))).moveRight
            [] [])).bind _ = _
      rw [PMF.pure_bind, FixedWidthCopy.frontier_move, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem frontier_ofBits (bits : List Bool) :
    FixedWidthCopy.frontier [] (bits.map some) = Tape.ofBits bits := by cases bits <;> rfl

/-- Every saved bit travels from the *actual* input tape to the output
prefix. The answer, if already loaded, stays at the output head. -/
theorem retrieve_run (called : Bool) (query : Key n κ) (table : Table n κ)
    (input output : Tape) (h : Stored query table table.length input) :
    runFor (input.left.length + 1 + ((compressionPacket query).length + 1) + table.length)
      (.move (.rewind called) state trace input output [] []) =
      PMF.pure (.move (.skip called) state trace
        { right := (SimulatorLookup.tableBits table).map some }
        { output with left := (compressionPacket query).reverse.map some ++
            output.left } [] []) := by
  obtain ⟨counter, hl, hc⟩ := h
  rw [eval_add, eval_add, eval_add, rewind_run, hc, PMF.pure_bind]
  have hs : runFor 1 (.move (.rewind called) state trace
      (FixedWidthCopy.frontier [] (storage query counter table)) output [] []) =
      PMF.pure (.move (.recover called) state trace
        (FixedWidthCopy.frontier [] ((compressionPacket query).map some ++ none ::
          (counter.map some ++ none :: (SimulatorLookup.tableBits table).map some)))
            output [] []) := by
    rw [TimedExecution.eval]
    simp only [storage, List.append_assoc, List.cons_append]
    exact PMF.pure_bind _ _
  rw [hs, PMF.pure_bind, recover_run, PMF.pure_bind, ← hl, skip_run]

end Foundation.Hash.Native.SimulatorIdealService
