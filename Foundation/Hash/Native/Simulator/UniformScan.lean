module

public import Foundation.Hash.Native.Simulator.UniformTransfer

/-!
# Scanning the table for keys and predecessors

Sequential lookup and predecessor extraction from immutable row cursors.
No ordering or uniqueness hypothesis is required.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Stack

theorem reversed_eq (x y : Bits n) :
    x.toList.reverse = y.toList.reverse ↔ x = y := by
  constructor
  · intro h
    have hv := congrArg List.reverse h
    rw [List.reverse_reverse, List.reverse_reverse] at hv
    have hd := congrArg (fixedBits n).decode hv
    rwa [decode_value, decode_value, Option.some.injEq] at hd
  · exact fun h => h ▸ rfl

theorem key_test (x y : Key n κ) :
    (((x.2.1 == y.2.1) && decide (x.1.toList.reverse = y.1.toList.reverse)) &&
      decide (x.2.2.toList.reverse = y.2.2.toList.reverse)) = (x == y) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, reversed_eq, Prod.ext_iff]
  tauto

def lookupEnd (cfg : Context) : Option (Bits n) → Command
  | some value => .emit value.toList.reverse []
  | none => .compare (.terminal cfg) cfg.key.block cfg.terminal cfg.key.marker

def searchEnd (cfg : Context) (fuel : Rows) (message : BitsStack) :
    Option (Bits n × Bits κ) → Command
  | some pair => .prepend cfg pair.1.toList.reverse fuel pair.2.toList.reverse (false :: message)
  | none => .draw cfg cfg.initial []

variable (oracle : BitOracle State) (state : State) (trace : History) (table : Rows)
    (initial : Bits n) (terminal : Bits κ) (query : Key n κ)
local notation "rr" => TimedExecution.eval (tick oracle)
local notation "work" => Runtime.work state trace table
local notation "cfg" => context initial terminal query

private theorem lookup_one (entry : Key n κ × Bits n) (rest : Table n κ) :
    rr (n + κ + 3) (work (.lookup cfg (rows (entry :: rest)))) =
      PMF.pure (work (if query == entry.1 then .emit entry.2.toList.reverse [] else
          .lookup cfg (rows rest))) := by
  have h₁ := compare_run oracle state trace table (.target cfg (rowBits entry) (rows rest))
    query.1.toList.reverse entry.1.1.toList.reverse (query.2.1 == entry.1.2.1) (by simp)
  have h₂ := compare_run oracle state trace table (.block cfg entry.2.toList.reverse (rows rest))
    query.2.2.toList.reverse entry.1.2.2.toList.reverse
    ((query.2.1 == entry.1.2.1) && decide (query.1.toList.reverse =
        entry.1.1.toList.reverse)) (by simp)
  rw [List.length_reverse, Bits.length_toList] at h₁ h₂
  rw [show n + κ + 3 = ((n + 1) + (κ + 1)) + 1 by omega, TimedExecution.eval]
  change (PMF.pure (work (.compare (.target cfg (rowBits entry) (rows rest))
    query.1.toList.reverse entry.1.1.toList.reverse (query.2.1 == entry.1.2.1)))).bind _ = _
  rw [PMF.pure_bind, eval_add, h₁, PMF.pure_bind]
  rw [key_test] at h₂
  exact h₂

theorem lookup_run (entries : Table n κ) :
    ∃ time, time ≤ entries.length * (n + κ + 3) + 1 ∧
      rr time (work (.lookup cfg (rows entries))) =
        PMF.pure (work (lookupEnd cfg (entries.lookup query))) := by
  induction entries with
  | nil =>
      refine ⟨1, by simp, ?_⟩
      rw [TimedExecution.eval]
      exact PMF.pure_bind _ _
  | cons entry rest ih =>
      have h := lookup_one oracle state trace table initial terminal query entry rest
      rcases entry with ⟨key, value⟩
      by_cases he : query = key
      · refine ⟨n + κ + 3, by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
        simpa [he, lookupEnd] using h
      · have hne := beq_eq_false_iff_ne.mpr he
        obtain ⟨time, hb, hr⟩ := ih
        refine ⟨(n + κ + 3) + time, by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
        rw [eval_add, h]
        simp [hne, PMF.pure_bind, hr, List.lookup_cons]

private theorem edge_lookup (entry : Key n κ × Bits n) (rest : Table n κ) (target : Bits n) :
    (dataEdges (entry :: rest)).lookup target =
      if !entry.1.2.1 && decide (target = entry.2) then some (entry.1.1, entry.1.2.2)
      else (dataEdges rest).lookup target := by
  rcases entry with ⟨⟨previous, marker, block⟩, value⟩
  cases marker
  · by_cases he : target = value
    · simp [dataEdges, he]
    · simp [dataEdges, List.lookup_cons, he, beq_eq_false_iff_ne.mpr he]
  · simp [dataEdges]

private theorem search_one (ctx : Context) (target : Bits n) (fuel : Rows) (message : BitsStack)
    (entry : Key n κ × Bits n) (rest : Table n κ) :
    rr (n + 2) (work (.search ctx target.toList.reverse fuel message (rows (entry :: rest)))) =
      PMF.pure (work (if !entry.1.2.1 && decide (target = entry.2)
        then .prepend ctx entry.1.1.toList.reverse fuel entry.1.2.2.toList.reverse
          (false :: message)
        else .search ctx target.toList.reverse fuel message (rows rest))) := by
  have h := compare_run oracle state trace table
    (.previous ctx target.toList.reverse fuel message (keyBits entry.1) (rows rest))
    target.toList.reverse entry.2.toList.reverse (!entry.1.2.1) (by simp)
  simp only [List.length_reverse, Bits.length_toList, reversed_eq] at h
  rw [TimedExecution.eval]
  change (PMF.pure (work (.compare (.previous ctx target.toList.reverse fuel message
    (keyBits entry.1) (rows rest)) target.toList.reverse entry.2.toList.reverse
          (!entry.1.2.1)))).bind _ = _
  rw [PMF.pure_bind]
  exact h

theorem search_run (ctx : Context) (target : Bits n) (fuel : Rows) (message : BitsStack)
    (entries : Table n κ) :
    ∃ time, time ≤ entries.length * (n + 2) + 1 ∧
      rr time (work (.search ctx target.toList.reverse fuel message (rows entries))) =
        PMF.pure (work (searchEnd ctx fuel message ((dataEdges entries).lookup target))) := by
  induction entries with
  | nil =>
      refine ⟨1, by simp, ?_⟩
      rw [TimedExecution.eval]
      exact PMF.pure_bind _ _
  | cons entry rest ih =>
      have h := search_one oracle state trace table ctx target fuel message entry rest
      rw [edge_lookup]
      split
      · rename_i he
        refine ⟨n + 2, by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
        rw [h, if_pos he]
        rfl
      · rename_i he
        obtain ⟨time, hb, hr⟩ := ih
        refine ⟨n + 2 + time, by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
        rw [eval_add, h, if_neg he, PMF.pure_bind, hr]

end Stack
end Foundation.Hash.Native.SimulatorUniform
