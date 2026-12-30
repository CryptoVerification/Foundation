module

public import Foundation.Isogeny.CTIDH.Layout

/-!
# A single batch of CTIDH Algorithm 2

A successful step consumes a unit of budget even if every exponent is
already zero. The invariant applies to every allowed choice of prime.
-/

@[expose] public section

namespace CTIDH.Batch

variable {n : ℕ} {G : Type} [CommGroup G]

/-- Remaining one-norm of an exponent vector. -/
def weight (e : Fin n → ℤ) := ∑ j, (e j).natAbs

/-- Class group element represented by this batch. -/
def element (g : Fin n → G) (e : Fin n → ℤ) := ∏ j, g j ^ e j

/-- The selector may pick a zero entry only when the batch has no work left. -/
abbrev Selector (n : ℕ) :=
  (e : Fin n → ℤ) → {j : Fin n // e j = 0 → ∀ i, e i = 0}

/-- Select the first nonzero exponent, using position zero as the default. -/
def first (h : 0 < n) : Selector n := fun e =>
  let s := Finset.univ.filter (fun i => e i ≠ 0)
  if hs : s.Nonempty then
    ⟨s.min' hs, fun hz => False.elim ((Finset.mem_filter.mp (s.min'_mem hs)).2 hz)⟩
  else
    ⟨⟨0, h⟩, fun _ i => by
      by_contra hi
      exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩

/-- Subtract the sign from one coordinate after a successful attempt. -/
def peel (e : Fin n → ℤ) (j : Fin n) : Fin n → ℤ :=
  Function.update e j (e j - (e j).sign)

/-- Element applied immediately on a successful attempt, including a dummy action. -/
def digit (g : Fin n → G) (e : Fin n → ℤ) (j : Fin n) := g j ^ (e j).sign

theorem digit_zero (g : Fin n → G) (e : Fin n → ℤ) (j : Fin n) (h : e j = 0) :
    digit g e j = 1 := by simp [digit, h]

theorem peel_element (g : Fin n → G) (e : Fin n → ℤ) (j : Fin n) :
    element g (peel e j) * digit g e j = element g e := by
  unfold element digit
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => g i ^ e i) (Finset.mem_univ j),
    mul_right_comm, ← zpow_add]
  congr 1
  · simp [peel]
  · exact Finset.prod_congr rfl fun i hi => by
      rw [peel, Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem peel_weight (e : Fin n → ℤ) (pick : Selector n) :
    weight (peel e (pick e).val) = weight e - 1 := by
  let j := (pick e).val
  by_cases hz : e j = 0
  · have zero : e = fun _ => 0 := funext ((pick e).property hz)
    subst e
    simp [weight, peel]
  · have x : (peel e j j).natAbs + 1 = (e j).natAbs := by
      rw [peel, Function.update_self]
      rcases lt_or_gt_of_ne hz with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]
        omega
      · rw [Int.sign_eq_one_of_pos h]
        omega
    have y : weight (peel e j) + 1 = weight e := by
      unfold weight
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun i => (e i).natAbs) (Finset.mem_univ j),
        add_right_comm, x]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        rw [peel, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    exact Nat.eq_sub_of_add_eq y

theorem zero_of_budget (e : Fin n → ℤ) (h : weight e ≤ 0) : ∀ i, e i = 0 := by
  intro i
  have hn : (e i).natAbs ≤ weight e :=
    Finset.single_le_sum (f := fun j => (e j).natAbs) (by simp) (Finset.mem_univ i)
  omega

end CTIDH.Batch
