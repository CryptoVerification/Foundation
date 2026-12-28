module

public import Foundation.Hash.Native.Simulator.NonterminalFresh
public import Foundation.Hash.Native.Simulator.TerminalReconstruct

/-!
# Tape layouts for the terminal check

Physical postconditions for the fixed-width terminal branch.

We use an explicit halt after protecting the query. This permits a charged
cell-by-cell transfer from the padded key-protection layout to the exact
reconstruction layout. The reconstruction code itself is unchanged. The
extra invariant locates *both* separators and every counter cell even when
the last search failed or the table contains a cycle.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorReconstruct
set_option maxHeartbeats 1000000
variable {n κ : Nat}

abbrev Key (n κ : Nat) := CompressionInput (Bits κ) (Bits n)
abbrev Table (n κ : Nat) := CompressionTable (Bits κ) (Bits n)
abbrev History := List (List Bool × List Bool)

/-- The leftmost blank is represented, so that returning the zipper to
its left edge exposes the complete saved key and a delimited counter. -/
def storage (query : Key n κ) (counter : List Bool) (table : Table n κ) : List (Option Bool) :=
  none :: (compressionPacket query).map some ++
    none :: counter.map some ++ none :: (SimulatorLookup.tableBits table).map some

def Stored (query : Key n κ) (table : Table n κ) (capacity : Nat) (input : Tape) : Prop :=
  ∃ counter, counter.length = capacity ∧ tapeContent input = storage query counter table

private theorem stored_counter (query : Key n κ) (table : Table n κ) (fuel used : Nat) :
    (none :: UnaryFuel.counterWith (SimulatorKeyProtect.savedContext query) fuel used).reverse ++
      (SimulatorLookup.tableBits table).map some =
      storage query (List.replicate fuel true ++ List.replicate used false) table := by
  simp [UnaryFuel.counterWith, SimulatorKeyProtect.savedContext, storage, List.reverse_append,
    ← List.map_reverse, List.append_assoc]

private theorem stored_start (query : Key n κ) (table : Table n κ) (fuel used : Nat)
    (target : Bits n) (suffix : List (Bits κ)) :
    Stored query table (fuel + used)
      (startWith (SimulatorKeyProtect.savedContext query) table fuel used target
        suffix).inputTape := by
  refine ⟨List.replicate fuel true ++ List.replicate used false, by simp, ?_⟩
  change tapeContent (FixedWidthCopy.frontier _ ((SimulatorLookup.tableBits table).map some)) = _
  rw [frontier_content _ _ (by simpa using table_nonempty table), stored_counter]

private theorem stored_empty (query : Key n κ) (table : Table n κ) (used : Nat) :
    Stored query table (0 + used)
      { left := SimulatorKeyProtect.savedContext query, current := none,
        right := List.replicate used (some false) ++
          none :: (SimulatorLookup.tableBits table).map some } := by
  refine ⟨List.replicate used false, by simp, ?_⟩
  simp [tapeContent, SimulatorKeyProtect.savedContext, storage,
    ← List.map_reverse, List.append_assoc]

private theorem stored_missing (query : Key n κ) (table : Table n κ) (fuel used : Nat) :
    Stored query table (fuel + 1 + used)
      { left := (table.flatMap SimulatorLookup.entryBits).reverse.map some ++
          none :: UnaryFuel.counterWith (SimulatorKeyProtect.savedContext query) fuel (used + 1),
        current := some false } := by
  refine ⟨List.replicate fuel true ++ List.replicate (used + 1) false, by simp; omega, ?_⟩
  rw [← stored_counter]
  simp [tapeContent, SimulatorLookup.tableBits, List.reverse_append,
    ← List.map_reverse, List.append_assoc]

/-- Strengthening of the native loop invariant for a subsequent physical
return. The time is the sum of executed native prefixes. -/
theorem reconstruct_stored (oracle : BitOracle State) (state : State) (trace : History)
    (initial : Bits n) (query : Key n κ) (table : Table n κ)
    (fuel used : Nat) (target : Bits n) (suffix : List (Bits κ)) :
    ∃ time result, time ≤ budget table fuel used ∧
      TimedExecution.eval (Reification.timedStep (code initial κ) oracle) time
        (NativeCode.frame state trace
          (startWith (SimulatorKeyProtect.savedContext query) table fuel used target suffix)) =
        PMF.pure (NativeCode.frame state trace result) ∧
      Represents (savedContext := SimulatorKeyProtect.savedContext query) table
        (MessagePrefixLoop.run initial table fuel target suffix).message result ∧
      Stored query table (fuel + used) result.inputTape := by
  induction fuel generalizing used target suffix with
  | zero =>
      by_cases ht : target = initial
      · subst target
        refine ⟨2 * n + 2, _, ?_, accepted_run oracle state trace initial table 0 used suffix, ?_,
          stored_start query table 0 used initial suffix⟩
        · have hb := round_le_budget table 0 used
          unfold roundBound at hb
          omega
        · simpa only [MessagePrefixLoop.run, ↓reduceIte] using
            accepted_represents (savedContext :=
              SimulatorKeyProtect.savedContext query) table 0 used initial suffix
      · obtain ⟨k, hk, hr⟩ := empty_run (savedContext := SimulatorKeyProtect.savedContext query)
          oracle state trace initial target table used suffix ht
        refine ⟨_, _, ?_, hr, ?_, stored_empty query table used⟩
        · have hb := round_le_budget table 0 used
          unfold roundBound at hb
          omega
        · simpa only [MessagePrefixLoop.run, if_neg ht] using
            empty_represents (savedContext := SimulatorKeyProtect.savedContext query)
              table used target suffix ((emptyPrefix initial κ).length + (n + 1))
  | succ fuel ih =>
      by_cases ht : target = initial
      · subst target
        refine ⟨2 * n + 2, _, ?_, accepted_run oracle state trace initial table
          (fuel + 1) used suffix, ?_,
          stored_start query table (fuel + 1) used initial suffix⟩
        · have hb := round_le_budget table (fuel + 1) used
          unfold roundBound at hb
          omega
        · simpa only [MessagePrefixLoop.run, ↓reduceIte] using
            accepted_represents (savedContext := SimulatorKeyProtect.savedContext query)
              table (fuel + 1) used initial suffix
      · cases hf : (MessagePrefixLoop.find target table).1 with
        | none =>
            obtain ⟨k, hk, hr⟩ := missing_run (savedContext :=
              SimulatorKeyProtect.savedContext query)
              oracle state trace initial target table fuel used suffix ht hf
            refine ⟨_, _, ?_, hr, ?_, stored_missing query table fuel used⟩
            · have hb := round_le_budget table (fuel + 1) used
              have hs := SimulatorPredecessorLookup.steps_bound target table
              unfold roundBound at hb
              nlinarith
            · simpa only [MessagePrefixLoop.run, if_neg ht, hf] using
                missing_represents (savedContext := SimulatorKeyProtect.savedContext query)
                  table fuel (used + 1) target suffix
                    ((searchPrefix initial κ).length + SimulatorPredecessorStep.missingPc n κ)
        | some pair =>
            rcases pair with ⟨previous, block⟩
            obtain ⟨k, before, after, hk, ht', hc⟩ := cycle_run
              (savedContext := SimulatorKeyProtect.savedContext query)
              oracle state trace initial target previous block table fuel used suffix ht hf
            obtain ⟨time, result, hb, hr, ho, hs⟩ := ih (used + 1) previous (block :: suffix)
            have hcap : fuel + (used + 1) = fuel + 1 + used := by omega
            refine ⟨(((5 * k + 4) + (6 * used + 7)) +
                (SimulatorPredecessorLookup.steps target table +
              (7 * n + 10 * κ + 13) +
                  (3 * (before.flatMap SimulatorLookup.entryBits).length + 5)) + 1) +
              time, result, ?_, ?_, ?_, hcap ▸ hs⟩
            · have h := cycle_bound table before after target previous block k used fuel hk ht'
              simp only [budget, hcap, Nat.add_mul, Nat.one_mul] at hb ⊢
              omega
            · rw [TimedExecution.eval_add, hc, PMF.pure_bind, hr]
            · simpa only [MessagePrefixLoop.run, if_neg ht, hf] using ho

end Foundation.Hash.Native.SimulatorIdealService
