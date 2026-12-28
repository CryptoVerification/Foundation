module

public import Foundation.Hash.Native.Simulator.TerminalResponse

/-!
# Servicing a cache miss in the ideal service

The entire miss path. Branching in these proofs identifies what the
physical guard and reconstruction flags actually did. Neither condition is
an argument of the transition function.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}

noncomputable def missLaw (ideal : Ideal n κ State) (state : State) (trace : History)
    (table : Table n κ) (query : Key n κ) : Option (List (Bits κ)) → PMF (Control State)
  | none => drawLaw state trace table query
  | some blocks => hashLaw ideal state trace table query blocks

def reconstructLimit (n κ count : Nat) : Nat :=
  (count + 1) * (count * (17 * n + 8 * κ + 26) + 20 * n + 10 * κ + 50 + 6 * count) +
    (callLimit n κ count + 1)

def guardLimit (n κ count : Nat) : Nat :=
  count * (12 * n + 8 * κ + 29) + n + 2 * κ + 18 +
    (11 * n + 12 * κ + 6 * count + 26) + 1

def missLimit (n κ count : Nat) : Nat :=
  guardLimit n κ count + ((2 * n + 2) + reconstructLimit n κ count + 1) +
    (5 * κ + 11 + (finishLimit n κ + 1))

theorem key_head (query : Key n κ) :
    ((compressionPacket query).reverse.map some ++ []).headD none ≠ none := by
  have hn : (compressionPacket query).reverse ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [List.length_reverse, compressionPacket_length, List.length_nil] at hl
    omega
  cases he : (compressionPacket query).reverse with
  | nil => exact False.elim (hn he)
  | cons => simp

theorem flagStart_eq (target : Bits n) (terminal : Bits κ) (table : Table n κ) :
    SimulatorFresh.startAtFlag (target, true, terminal) table [] =
      SimulatorTerminalFuel.flagStart target terminal table := by
  simp only [SimulatorFresh.startAtFlag, SimulatorFresh.start,
    SimulatorTerminalFuel.flagStart, List.append_nil]
  cases SimulatorLookup.tableBits table <;> rfl

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (state : State) (trace : History) (table : Table n κ)
local notation "settles" => Settles (step initial terminal ideal)

theorem reconstruction_settles (query : Key n κ) :
    settles (reconstructLimit n κ table.length)
      (.run .reconstruct (NativeCode.frame state trace
        (SimulatorReconstruct.startWith (SimulatorKeyProtect.savedContext query)
          table table.length 0 query.1 [])))
      (missLaw ideal state trace table query (messagePrefix initial table
          table.length query.1)) := by
  obtain ⟨time, machine, hb, hr, ⟨hh, hf, hm, _⟩, hs⟩ :=
    reconstruct_stored (bitOracle ideal) state trace initial query table table.length 0 query.1 []
  have eq : (MessagePrefixLoop.run initial table table.length query.1 []).message =
      messagePrefix initial table table.length query.1 := by simp [MessagePrefixLoop.run_eq]
  rw [eq] at hf hm
  have post : settles (callLimit n κ table.length)
      (handoff .reconstruct (NativeCode.frame state trace machine))
      (missLaw ideal state trace table query (messagePrefix initial table
          table.length query.1)) := by
    cases h : messagePrefix initial table table.length query.1 with
    | none =>
        rw [h] at hf
        simp only [handoff, NativeCode.frame, hf, Option.isSome_none, Bool.false_eq_true,
          Option.some.injEq, ↓reduceIte, missLaw]
        exact (failed_settles initial terminal ideal state trace query table
          machine.inputTape hs).mono
          (by unfold callLimit; omega)
    | some blocks =>
        have length := MessagePrefixLoop.run_message_length initial table
          table.length query.1 [] blocks
          (eq.trans h)
        rw [List.length_nil, Nat.add_zero] at length
        rw [h] at hf
        simp only [handoff, NativeCode.frame, hf, Option.isSome_some, ↓reduceIte,
          pop, hm blocks h, missLaw]
        exact successful_settles initial terminal ideal state trace query table machine.inputTape hs
          blocks length machine.outputTape.left
  have hs' := segment_pure initial terminal ideal .reconstruct hr hh post
  exact hs'.mono (Nat.add_le_add_right hb _)

theorem accepted_settles (target : Bits n) :
    settles (missLimit n κ table.length)
      (.run .guard (NativeCode.frame state trace
          (SimulatorTerminalFuel.flagStart target terminal table)))
      (missLaw ideal state trace table (target, true, terminal)
        (messagePrefix initial table table.length target)) := by
  let query : Key n κ := (target, true, terminal)
  let final := SimulatorKeyProtect.finish table table.length query
  obtain ⟨pc, hg⟩ := guard_accept (bitOracle ideal) state trace target terminal table
  have ht := transfer_run initial terminal ideal state trace .target final.inputTape
    (List.replicate (table.length + 2) none) target.toList
    ([none, some false] ++ List.replicate (κ + 1) none) rfl
  rw [Bits.length_toList, ← List.append_assoc] at ht
  have post : settles ((2 * n + 2) + reconstructLimit n κ table.length)
      (handoff .guard (NativeCode.frame state trace { final with pc := pc, halted := true }))
      (missLaw ideal state trace table query (messagePrefix initial table
          table.length target)) := by
    have exit : handoff .guard (NativeCode.frame state trace { final with
      pc := pc, halted := true }) =
        .move (.collect .target) state trace final.inputTape final.outputTape [] [] := by
      have left : final.outputTape.left.headD none = none := by
        change (List.replicate (table.length + 2) (none : Option Bool)).headD none = none
        rw [List.replicate_succ]
        rfl
      simp only [handoff, NativeCode.frame, left, ↓reduceIte]
    rw [exit]
    exact Settles.pre ht (reconstruction_settles initial terminal ideal state trace table query)
  have h := segment_pure initial terminal ideal .guard hg rfl post
  have he : guardTime table = guardLimit n κ table.length := by
    rw [guardTime, SimulatorTerminalFuel.steps_eq, guardLimit]
  exact h.mono (by rw [he, missLimit]; omega)

theorem miss_settles (query : Key n κ) :
    settles (missLimit n κ table.length)
      (.run .guard (NativeCode.frame state trace (SimulatorFresh.startAtFlag query table [])))
      (missLaw ideal state trace table query (terminalMessage initial terminal table query)) := by
  by_cases ht : query.2.1 = true ∧ query.2.2 = terminal
  · rcases query with ⟨target, marker, block⟩
    change marker = true ∧ block = terminal at ht
    obtain ⟨hm, hb⟩ := ht
    subst marker
    subst block
    rw [flagStart_eq]
    simpa only [terminalMessage, and_self, ↓reduceIte] using
      accepted_settles initial terminal ideal state trace table target
  · obtain ⟨time, pc, hb, hr⟩ := guard_reject (bitOracle ideal) state trace query terminal table ht
    have exit : handoff .guard (NativeCode.frame state trace
        { SimulatorFresh.startAtFlag query table [] with pc := pc, halted := true }) =
        .run .draw (NativeCode.frame state trace (SimulatorFresh.start query table [])) := by
      simp only [handoff, NativeCode.frame, SimulatorFresh.startAtFlag, SimulatorFresh.start,
        if_neg (key_head query)]
    have post := draw_settles initial terminal ideal state trace query table
    rw [← exit] at post
    rw [terminalMessage, if_neg ht, missLaw]
    exact (segment_pure initial terminal ideal .guard hr rfl post).mono (by unfold missLimit; omega)

end Foundation.Hash.Native.SimulatorIdealService
