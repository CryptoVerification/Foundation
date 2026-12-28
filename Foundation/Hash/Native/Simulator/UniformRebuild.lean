module

public import Foundation.Hash.Native.Simulator.UniformResponse
public import Foundation.Hash.Native.Simulator.UniformScan

/-!
# Rebuilding a chain with a row cursor

Uniform reconstruction uses the remaining row cursor as its descending
measure. A cycle exhausts the cursor, collisions take the first predecessor,
and the IV is always checked before trying to consume a row.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Stack

def rebuildLimit (n κ count fuel : Nat) :=
  (fuel + 1) * iterationTime n κ count + transferTime n (requestLimit κ count)

def failedInitial (ctx : Context) (target message : BitsStack) (table : Rows) : Rows → Command
  | [] => .draw ctx ctx.initial []
  | _ :: tail => .search ctx target tail message table

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (state : State) (trace : History) (table : Table n κ) (query : Key n κ)
local notation "rs" => tick (bitOracle ideal)
local notation "ctx" => context initial terminal query
local notation "work" => Runtime.work state trace (rows table)

theorem check_run (target : Bits n) (fuel : Rows) (suffix : List (Bits κ)) :
    TimedExecution.eval rs (n + 1) (work (checkInitial ctx target.toList.reverse fuel
        (hashRequest suffix))) =
      PMF.pure (work (if target = initial then .prepare ctx (hashRequest suffix) []
        else failedInitial ctx target.toList.reverse (hashRequest suffix) (rows table) fuel)) := by
  have h := compare_run (bitOracle ideal) state trace (rows table)
    (.initial ctx target.toList.reverse fuel (hashRequest suffix)) target.toList.reverse
    initial.toList.reverse true (by simp)
  simp only [List.length_reverse, Bits.length_toList, reversed_eq, Bool.true_and, compared,
    decide_eq_true_eq] at h
  cases fuel <;> exact h

private theorem check_iv (fuel : Rows) (suffix : List (Bits κ)) (h : suffix.length ≤ table.length) :
    Settles rs (rebuildLimit n κ table.length fuel.length)
      (work (checkInitial ctx initial.toList.reverse fuel (hashRequest suffix)))
      (respond ideal state trace table query (some suffix)) := by
  have hc := check_run initial terminal ideal state trace table query initial fuel suffix
  rw [if_pos rfl] at hc
  have hlen : (hashRequest suffix).length ≤ requestLimit κ table.length :=
    by
      rw [hashRequest_length, requestLimit]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  have htime : transferTime n (hashRequest suffix).length ≤
    transferTime n (requestLimit κ table.length) :=
    by unfold transferTime; gcongr
  refine (Settles.pre hc (hash_response initial terminal ideal state trace
      table query suffix)).mono ?_
  rw [rebuildLimit, Nat.add_mul, Nat.one_mul]
  unfold iterationTime
  omega

theorem rebuild (fuel : Rows) (target : Bits n) (suffix : List (Bits κ))
    (h : fuel.length + suffix.length ≤ table.length) :
    Settles rs (rebuildLimit n κ table.length fuel.length)
      (work (checkInitial ctx target.toList.reverse fuel (hashRequest suffix)))
      (respond ideal state trace table query
        ((messagePrefix initial table fuel.length target).map (fun blocks =>
              blocks ++ suffix))) := by
  induction fuel generalizing target suffix with
  | nil =>
      rw [List.length_nil, messagePrefix]
      by_cases ht : target = initial
      · subst target
        simpa only [↓reduceIte, Option.map_some, List.nil_append, List.length_nil] using
          check_iv initial terminal ideal state trace table query [] suffix (by simpa using h)
      · have hc := check_run initial terminal ideal state trace table query target [] suffix
        rw [if_neg ht, failedInitial] at hc
        rw [if_neg ht, Option.map_none]
        refine (Settles.pre hc (local_response initial terminal ideal state
            trace table query)).mono ?_
        simp only [rebuildLimit, Nat.zero_add, Nat.one_mul, iterationTime, transferTime]
        omega
  | cons row fuel ih =>
      rw [List.length_cons, messagePrefix]
      by_cases ht : target = initial
      · subst target
        simpa only [↓reduceIte, Option.map_some, List.nil_append, List.length_cons] using
          check_iv initial terminal ideal state trace table query (row :: fuel) suffix (by omega)
      · have hc := check_run initial terminal ideal state trace table query target
          (row :: fuel) suffix
        rw [if_neg ht, failedInitial] at hc
        rw [if_neg ht]
        obtain ⟨time, hb, hr⟩ := search_run (bitOracle ideal) state trace (rows table)
          ctx target fuel (hashRequest suffix) table
        cases hm : (dataEdges table).lookup target with
        | none =>
            rw [hm, searchEnd] at hr
            simp only [Option.map_none]
            refine (Settles.pre hc (Settles.pre hr
              (local_response initial terminal ideal state trace table query))).mono ?_
            rw [rebuildLimit, Nat.add_mul, Nat.one_mul]
            unfold iterationTime transferTime
            omega
        | some pair =>
            obtain ⟨previous, block⟩ := pair
            rw [hm, searchEnd] at hr
            have hs := prepend_block (bitOracle ideal) state trace (rows table)
              ctx previous.toList.reverse fuel block suffix
            have hn := ih previous (block :: suffix) (by simp only [List.length_cons] at h ⊢; omega)
            simp only [Option.map_map, Function.comp_def, List.append_assoc, List.singleton_append]
            refine (Settles.pre hc (Settles.pre hr (Settles.pre hs hn))).mono ?_
            unfold rebuildLimit
            rw [show (fuel.length + 1 + 1) * iterationTime n κ table.length =
              (fuel.length + 1) * iterationTime n κ table.length + iterationTime n κ table.length by
              rw [Nat.succ_mul]]
            unfold iterationTime
            omega

theorem terminal_run :
    TimedExecution.eval rs (κ + 1) (work (lookupEnd (n := n) ctx none)) =
      PMF.pure (work (if query.2.1 = true ∧ query.2.2 = terminal then
        checkInitial ctx query.1.toList.reverse (rows table) (hashRequest ([] : List (Bits κ)))
        else .draw ctx (ctx).initial [])) := by
  have hc := compare_run (bitOracle ideal) state trace (rows table)
    (.terminal ctx) query.2.2.toList.reverse terminal.toList.reverse query.2.1 (by simp)
  simp only [List.length_reverse, Bits.length_toList, compared, Bool.and_eq_true,
    decide_eq_true_eq, reversed_eq] at hc
  exact hc

theorem miss_response :
    Settles rs ((κ + 1) + rebuildTime n κ table.length) (work (lookupEnd (n := n) ctx none))
      (respond ideal state trace table query (terminalMessage initial terminal table query)) := by
  have hc := terminal_run initial terminal ideal state trace table query
  rw [terminalMessage]
  by_cases ht : query.2.1 = true ∧ query.2.2 = terminal
  · rw [if_pos ht] at hc ⊢
    have h := rebuild initial terminal ideal state trace table query (rows table) query.1 []
      (by simp [rows])
    have hl : (rows table).length = table.length := by simp [rows]
    simp only [hl, List.append_nil, Option.map_id_fun'] at h
    exact Settles.pre hc h
  · rw [if_neg ht] at hc ⊢
    refine Settles.pre hc ((local_response initial terminal ideal state trace table query).mono ?_)
    unfold rebuildTime transferTime
    omega

theorem lookup_response :
    Settles rs (searchTime n κ table.length) (work (.lookup ctx (rows table)))
      ((compressionLaw initial terminal ideal table state query).map (encodeFinal trace)) := by
  rw [response_branches]
  obtain ⟨time, hb, hr⟩ := lookup_run (bitOracle ideal) state trace (rows table)
    initial terminal query table
  cases hl : table.lookup query with
  | some value =>
      rw [hl, lookupEnd] at hr
      refine (Settles.pre hr (cached_response ideal state trace table value)).mono ?_
      unfold searchTime rebuildTime transferTime
      omega
  | none =>
      rw [hl] at hr
      exact (Settles.pre hr (miss_response initial terminal ideal state trace table query)).mono
        (by unfold searchTime; omega)

theorem typed_settles :
    Settles rs (uniformTime n κ table.length)
      (begin initial.toList terminal.toList (rows table) state trace (rawQuery query))
      ((compressionLaw initial terminal ideal table state query).map (encodeFinal trace)) :=
  Settles.pre (begin_run (bitOracle ideal) state trace (rows table) initial terminal query)
    (lookup_response initial terminal ideal state trace table query)

end Stack
end Foundation.Hash.Native.SimulatorUniform
