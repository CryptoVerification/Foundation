module

public import Foundation.Isogeny.SQIsign.Hints.Torsion

/-!
# Independent public generators from the accepted counter

The first, second and sum points survive at the top two-torsion layer.
The sum has square x-coordinate, so it maps to the distinguished point
(0, 0). This remains true for either sign chosen by ProjectiveDifference.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus WeierstrassCurve.Affine

variable {p : Nat} [Modulus p] {A : K p} {k c h j : Nat}

/-- The cofactor used by both algorithms at precision e. -/
def cofactor (p e : Nat) := (p + 1) / 2 ^ e

/-- Scaling on the two-primary part from e bits to t bits. -/
def lower (e t : Nat) := 2 ^ (e - t)

omit [Modulus p] in
theorem cofactor_eq {e : Nat} (div : 2 ^ e ∣ p + 1) :
    2 ^ e * cofactor p e = p + 1 :=
  Nat.mul_div_cancel' div

omit [Modulus p] in
theorem cofactor_lower {e t : Nat} (div : 2 ^ e ∣ p + 1) (le : t ≤ e) :
    lower e t * cofactor p e = cofactor p t := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ t by positivity)
  rw [← Nat.mul_assoc, lower, ← pow_add, Nat.add_sub_of_le le, cofactor_eq div,
    cofactor_eq ((pow_dvd_pow 2 le).trans div)]

theorem Maximal.dvd (M : Maximal A k c) {e : Nat} (le : e ≤ k + 1) : 2 ^ e ∣ p + 1 := by
  rw [M.factor]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 le) _

theorem Maximal.top (M : Maximal A k c) (le : j ≤ k) :
    2 ^ j * cofactor p (j + 1) = 2 ^ k * c := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← Nat.mul_assoc, ← pow_succ', cofactor_eq (M.dvd (by omega)),
    ← Nat.mul_assoc, ← pow_succ', M.factor]

/-- Preconditions of the honest counter search and the public group facts. -/
structure Ready (A : K p) (k c h : Nat) : Prop where
  /-- Rational torsion on the source and its two-isogenous quotient. -/
  group : Maximal A k c
  /-- The special starting curve uses a separately supplied basis. -/
  nonzero : A ≠ 0
  /-- The first acceptable counter was found. -/
  hit : search A = some h

namespace Ready

variable (H : Ready A k c h)

private theorem on_first (H : Ready A k c h) :
    (curve A).Nonsingular (first A h) (root (rhs A (first A h))) :=
  nonsingular H.group.regular (root_sq_of_norm ((square_iff _).mp (point_test H.hit)))

private theorem on_second (H : Ready A k c h) :
    (curve A).Nonsingular (-first A h - A) (root (rhs A (-first A h - A))) :=
  nonsingular H.group.regular (root_sq_of_norm ((square_iff _).mp (partner_test H.hit)))

/-- Affine lift of the first public x-coordinate. -/
def P (H : Ready A k c h) : Points A :=
  .some _ _ (nonsingular H.group.regular
    (root_sq_of_norm ((square_iff _).mp (point_test H.hit))))

/-- Affine lift of its partner from line 17. -/
def Q (H : Ready A k c h) : Points A :=
  .some _ _ (nonsingular H.group.regular
    (root_sq_of_norm ((square_iff _).mp (partner_test H.hit))))

/-- Generators after removing the cofactor. -/
def R (H : Ready A k c h) (e : Nat) := cofactor p e • H.P

/-- Partner after removing the cofactor, before the final permutation. -/
def S (H : Ready A k c h) (e : Nat) := cofactor p e • H.Q

include H

theorem separate : X H.P ≠ X H.Q := by
  obtain ⟨_, _, d⟩ := H.group.split
  exact d.separate (nonsquare H.nonzero H.hit) (point_test H.hit)

theorem first_top : (2 ^ k * c : Nat) • H.P ≠ 0 := by
  intro e
  exact not_double (P := H.P) (nonsquare H.nonzero H.hit) (H.group.divisible e)

theorem second_top : (2 ^ k * c : Nat) • H.Q ≠ 0 := by
  obtain ⟨z, hz⟩ := ratio H.hit
  intro e
  exact not_double (P := H.Q)
    (partner_nonsquare hz (nonsquare H.nonzero H.hit) (point_test H.hit)) (H.group.divisible e)

theorem sum_top : (2 ^ k * c : Nat) • (H.P + H.Q) = marked H.group.regular := by
  have sum : first A h + (-first A h - A) = -A := by ring
  refine Dual.marked_top H.group.regular (fun U => by rw [← H.group.factor, H.group.target])
    H.group.odd_part (square_sum H.on_first H.on_second sum H.separate) ?_ (H.group.kill _)
  obtain ⟨_, _, d⟩ := H.group.split
  have ny : root (rhs A (first A h)) ≠ 0 := by
    intro zero
    have kill : (2 : Nat) • H.P = 0 := (two_y H.on_first).mpr zero
    have le := H.group.large
    obtain ⟨u, hu⟩ := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k ≠ 0)) c
    exact H.first_top (by rw [hu, Nat.mul_comm, mul_smul, kill, nsmul_zero])
  intro e
  exact sum_not_double H.on_first H.on_second ny d sum H.separate
    (nonsquare H.nonzero H.hit) (H.group.divisible e)

theorem kills (le : j ≤ k) (P : Points A) :
    (2 ^ (j + 1) : Nat) • cofactor p (j + 1) • P = 0 := by
  rw [← mul_smul, cofactor_eq (H.group.dvd (by omega)), H.group.source]

theorem nonzero_sum (le : j ≤ k) :
    (2 ^ j : Nat) • (H.R (j + 1) + H.S (j + 1)) = marked H.group.regular := by
  rw [R, S, ← nsmul_add, ← mul_smul, H.group.top le, H.sum_top]

theorem nonzero_diff (le : j ≤ k) :
    (2 ^ j : Nat) • (H.R (j + 1) - H.S (j + 1)) = marked H.group.regular := by
  have eq := H.kills le H.Q
  rw [pow_succ', mul_smul, two_smul] at eq
  erw [nsmul_sub, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left eq, ← nsmul_add]
  exact H.nonzero_sum le

theorem independent (le : j ≤ k) :
    ∀ a b : Nat, a • H.R (j + 1) + b • H.S (j + 1) = 0 →
      2 ^ (j + 1) ∣ a ∧ 2 ^ (j + 1) ∣ b := by
  apply Torsion.independent (Or.inl rfl) j (H.kills le H.P) (H.kills le H.Q)
  · rw [← mul_smul, H.group.top le]
    exact H.first_top
  · rw [← mul_smul, H.group.top le]
    exact H.second_top
  · erw [← sub_ne_zero, ← nsmul_sub, H.nonzero_diff le]
    exact Point.some_ne_zero _
  · erw [Ne, eq_neg_iff_add_eq_zero, ← nsmul_add, H.nonzero_sum le]
    exact Point.some_ne_zero _

/-- A fully independent two-power basis before the final permutation. -/
def basis (H : Ready A k c h) (le : j ≤ k) : SIDH.Basis (Points A) (2 ^ (j + 1)) :=
  ⟨H.R (j + 1), H.S (j + 1), H.kills le H.P, H.kills le H.Q, H.independent le⟩

end Ready
end SQIsign.Hints
