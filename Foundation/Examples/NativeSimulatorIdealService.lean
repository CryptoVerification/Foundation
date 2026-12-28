module

public import Foundation.Hash.Native.Simulator.IdealCalls

/-!
# The first ready state of an ideal simulator service

Examples at the actual first ready configuration. They use an ideal
service with an externally visible counter, so a spurious call cannot be
hidden by a constant reply.
-/

@[expose] public section

namespace Foundation.Examples.NativeSimulatorIdealService

open Foundation.Hash Foundation.Hash.Native Foundation.Hash.Native.SimulatorIdealService
open Foundation.Probability TimedExecution

def z : Bits 1 := fun _ => false
def o : Bits 1 := fun _ => true

private theorem distinct : o ≠ z := by
  intro he
  have h := congrFun he (0 : Fin 1)
  change true = false at h
  cases h

noncomputable def counter : Ideal 1 1 Nat :=
  fun state _ => PMF.pure (state + 1, o)

noncomputable def run (table : Table 1 1) (packet : List Bool) :=
  (runToBoundary (step z o counter) boundary (roundLimit 1 1 table.length)
    (beginRound (saved 5 [] table) packet)).map Prod.fst

def terminalKey : Key 1 1 := (o, true, o)
def selfLoop : Table 1 1 := [((o, false, o), o)]
def collision : Table 1 1 := [((z, false, z), o), ((o, false, o), o)]

private theorem marker_mismatch (x y u v : Bits 1) :
    ((x, true, y) == (u, false, v)) = false :=
  beq_eq_false_iff_ne.mpr (by simp)

theorem duplicate_hit :
    run [(terminalKey, z), (terminalKey, o)] (rawQuery terminalKey) =
      PMF.pure (returned 5 [] [(terminalKey, z), (terminalKey, o)] z) := by
  rw [run, stopped_law, specification_branches]
  simp

theorem ordinary_miss :
    run [] (rawQuery (z, false, o)) = drawLaw 5 [] [] (z, false, o) := by
  rw [run, stopped_law, specification_branches]
  simp [terminalMessage, missLaw]

theorem cycle_exhausted :
    run selfLoop (rawQuery terminalKey) = drawLaw 5 [] selfLoop terminalKey := by
  rw [run, stopped_law, specification_branches]
  simp [selfLoop, terminalKey, List.lookup, marker_mismatch, terminalMessage, messagePrefix,
    dataEdges, distinct, missLaw]

theorem collision_first_predecessor :
    run collision (rawQuery terminalKey) =
      PMF.pure (remember 6 [(hashRequest [z], o.toList)] collision terminalKey o) := by
  rw [run, stopped_law, specification_branches]
  simp [collision, terminalKey, List.lookup, marker_mismatch, terminalMessage,
    messagePrefix, dataEdges,
    distinct, missLaw, hashLaw, counter, PMF.pure_map]

theorem empty_message :
    run [] (rawQuery (z, true, o)) =
      PMF.pure (remember 6 [(hashRequest ([] : List (Bits 1)), o.toList)] [] (z, true, o) o) := by
  rw [run, stopped_law, specification_branches]
  simp [terminalMessage, messagePrefix, missLaw, hashLaw, counter, PMF.pure_map]

theorem invalid_sentinel :
    run selfLoop [true, false, true, true] = PMF.pure (.returned (saved 5 [] selfLoop) []) := by
  have bad : parseQuery 1 1 [true, false, true, true] = none := by
    rw [parseQuery_none_iff]
    rintro ⟨key, _, he⟩
    have h := congrArg List.reverse he
    simp [List.reverse_append] at h
  rw [run, stopped_law, specification, bad]
  exact PMF.pure_map _ _

theorem zero_width (initial terminal : Bits 0) (ideal : Ideal 0 0 Unit) :
    (runToBoundary (step initial terminal ideal) boundary (roundLimit 0 0 ([] : Table 0 0).length)
      (beginRound (saved () [] ([] : Table 0 0)) (rawQuery (initial, true,
            terminal)))).map Prod.fst =
      hashLaw ideal () [] [] (initial, true, terminal) [] := by
  rw [stopped_law, specification_branches]
  simp [terminalMessage, messagePrefix, missLaw]

end Foundation.Examples.NativeSimulatorIdealService
