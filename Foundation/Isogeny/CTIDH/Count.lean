module

public import Foundation.Isogeny.CTIDH.Batch
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Exact cardinality of a CTIDH batch

The first coordinate yields the Delannoy recurrence. The same recurrence
for the binomial sum gives the cardinality without enumerating any keys.
-/

@[expose] public section

namespace CTIDH.Count

open Batch

variable {n m : ℕ}

/-- Prefix an integral coordinate. -/
def cons (z : ℤ) (v : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) z v

theorem weight_cons (z : ℤ) (v : Fin n → ℤ) :
    weight (cons z v) = z.natAbs + weight v := by
  simp [weight, cons, Fin.sum_univ_succ]

theorem split_weight (v : Fin (n + 1) → ℤ) :
    weight v = (v 0).natAbs + weight (Fin.tail v) := by
  simp [weight, Fin.sum_univ_succ, Fin.tail]

/-- Expand the head away from zero, leaving a gap at 0 and -1. -/
def up (z : ℤ) := if z < 0 then z - 1 else z + 1

/-- Invert the expansion outside the gap. -/
def down (z : ℤ) := if z < 0 then z + 1 else z - 1

theorem up_abs (z : ℤ) : (up z).natAbs = z.natAbs + 1 := by
  unfold up
  split <;> omega

theorem down_abs (z : ℤ) (hz : z ≠ 0) : (down z).natAbs + 1 = z.natAbs := by
  unfold down
  split <;> omega

theorem up_down (z : ℤ) (hz : z ≠ 0) (ho : z ≠ -1) : up (down z) = z := by
  unfold down up
  split_ifs <;> omega

theorem down_up (z : ℤ) : down (up z) = z := by
  unfold down up
  split_ifs <;> omega

/-- Three disjoint parts of the larger ball. -/
abbrev Parts (n m : ℕ) := Ball n (m + 1) ⊕ Ball n m ⊕ Ball (n + 1) m

/-- Partition by head 0, head -1, and the remaining heads. -/
def splitBall (v : Ball (n + 1) (m + 1)) : Parts n m :=
  let h := (split_weight v.val).symm.trans_le v.property
  if hz : v.val 0 = 0 then
    .inl ⟨Fin.tail v.val, by exact le_trans (Nat.le_add_left _ _) h⟩
  else if ho : v.val 0 = -1 then
    .inr (.inl ⟨Fin.tail v.val, by change weight _ ≤ m; omega⟩)
  else
    .inr (.inr ⟨cons (down (v.val 0)) (Fin.tail v.val), by
      change weight _ ≤ m
      rw [weight_cons]
      have := down_abs _ hz
      omega⟩)

/-- Rebuild a batch from the selected part. -/
def joinBall : Parts n m → Ball (n + 1) (m + 1)
  | .inl v => ⟨cons 0 v.val, by
      change weight _ ≤ m + 1
      rw [weight_cons, Int.natAbs_zero, zero_add]
      exact v.property⟩
  | .inr (.inl v) => ⟨cons (-1) v.val, by
      change weight _ ≤ m + 1
      rw [weight_cons]
      have h : weight v.val ≤ m := v.property
      omega⟩
  | .inr (.inr v) => ⟨cons (up (v.val 0)) (Fin.tail v.val), by
      change weight _ ≤ m + 1
      rw [weight_cons, up_abs]
      have := (split_weight v.val).symm.trans_le v.property
      omega⟩

theorem join_split (v : Ball (n + 1) (m + 1)) : joinBall (splitBall v) = v := by
  apply Subtype.ext
  unfold splitBall
  split
  · rename_i h
    simp only [joinBall, cons, ← h, Fin.cons_self_tail]
  · split
    · rename_i h
      simp only [joinBall, cons, ← h, Fin.cons_self_tail]
    · rename_i hz ho
      simp [joinBall, cons, up_down _ hz ho]

theorem split_join (v : Parts n m) : splitBall (joinBall v) = v := by
  rcases v with v | v | v
  · simp [joinBall, splitBall, cons]
  · simp [joinBall, splitBall, cons]
  · have z : up (v.val 0) ≠ 0 := by unfold up; split <;> omega
    have o : up (v.val 0) ≠ -1 := by unfold up; split <;> omega
    simp [joinBall, splitBall, cons, z, o, down_up]

theorem recurrence (n m : ℕ) :
    Fintype.card (Ball (n + 1) (m + 1)) =
      Fintype.card (Ball n (m + 1)) +
        (Fintype.card (Ball n m) + Fintype.card (Ball (n + 1) m)) := by
  let e : Ball (n + 1) (m + 1) ≃ Parts n m := ⟨splitBall, joinBall, join_split, split_join⟩
  rw [Fintype.card_congr e]
  unfold Parts
  rw [Fintype.card_sum, Fintype.card_sum]

/-- Binomial summand for support size k. -/
def term (n m k : ℕ) := n.choose k * m.choose k * 2 ^ k

/-- CTIDH Lemma 1. Terms beyond m vanish. -/
def phi (n m : ℕ) := ∑ k ∈ Finset.range (n + 1), term n m k

theorem pascal (n m k : ℕ) :
    term (n + 1) (m + 1) (k + 1) + term n m (k + 1) =
      term (n + 1) m (k + 1) + term n (m + 1) (k + 1) + 2 * term n m k := by
  simp only [term, Nat.choose_succ_succ, pow_succ]
  ring

theorem phi_step (n m : ℕ) :
    phi (n + 1) m = (∑ k ∈ Finset.range (n + 1), term (n + 1) m (k + 1)) + 1 := by
  rw [phi, Finset.sum_range_succ']
  simp [term]

theorem phi_pad (n m : ℕ) :
    phi n m = (∑ k ∈ Finset.range (n + 1), term n m (k + 1)) + 1 := by
  have h := Finset.sum_range_succ' (term n m) (n + 1)
  rw [Finset.sum_range_succ] at h
  simpa [term, Nat.choose_eq_zero_of_lt, phi] using h

theorem phi_recurrence (n m : ℕ) :
    phi (n + 1) (m + 1) = phi n (m + 1) + (phi n m + phi (n + 1) m) := by
  have h := Finset.sum_congr (s₁ := Finset.range (n + 1)) rfl fun k _ => pascal n m k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have sum : (∑ k ∈ Finset.range (n + 1), term n m k) = phi n m := rfl
  rw [sum] at h
  have a := phi_pad n m
  have b := phi_pad n (m + 1)
  have c := phi_step n m
  have d := phi_step n (m + 1)
  omega

theorem card (n m : ℕ) : Fintype.card (Ball n m) = phi n m := by
  induction n generalizing m with
  | zero =>
    rw [show phi 0 m = 1 by simp [phi, term]]
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨fun _ => 0, by simp⟩, fun v => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  | succ n ih =>
    induction m with
    | zero =>
      have h : phi (n + 1) 0 = 1 := by
        rw [phi_step]
        simp [term]
      rw [h, Fintype.card_eq_one_iff]
      exact ⟨⟨fun _ => 0, by simp⟩, fun v => Subtype.ext (funext (zero_of_budget _ v.property))⟩
    | succ m hm => rw [recurrence, ih, ih, hm, phi_recurrence]

theorem layout (L : Layout) :
    Fintype.card L.Secret = ∏ i, phi (L.width i) (L.radius i) := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card _ _

end CTIDH.Count
