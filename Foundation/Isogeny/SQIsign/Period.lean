module

public import Foundation.Isogeny.SQIsign.Hints.Torsion

/-!
# Transferring the odd exponent through the marked quotient

An independent two-power pair and the exact cardinality bound the
remaining exponent by c². The dual abscissa relation commutes with
doubling. A short period modulo c on the quotient recovers the sharper
bound c on the original curve, even when the key degree shares a factor
with the odd cofactor.
-/

@[expose] public section

namespace SQIsign.Base

open Isogeny Isogeny.Modulus Hints

variable {c b f p : Nat}

/-- A period of doubling on the odd component, allowing both signs of a lift. -/
structure Period (c b : Nat) : Prop where
  /-- Doubling b times fixes the c-torsion. -/
  fixed : c ∣ 2 ^ b - 1
  /-- An orbit returning with equal sign has order dividing c. -/
  same : Nat.gcd (c ^ 2) (2 * (2 ^ b - 1)) ∣ c
  /-- The abscissa alone also allows the negative sign. -/
  opposite : Nat.gcd (c ^ 2) (2 * (2 ^ b + 1)) ∣ c

theorem LI.period : Period 3 2 := by constructor <;> decide
theorem LIII.period : Period 27 18 := by constructor <;> decide
theorem LV.period : Period 17 8 := by constructor <;> decide

private theorem residual {G : Type} [AddCommGroup G] (B : SIDH.Basis G (2 ^ f))
    (size : Nat.card G = (2 ^ f * c) ^ 2) (P : G) :
    (c ^ 2 : Nat) • (2 ^ f : Nat) • P = 0 := by
  let u := Torsion.coordinates B
  have r : Nat.card u.range = (2 ^ f) ^ 2 := by
    have h : Function.Injective u := Torsion.coordinates_injective B
    change Nat.card (Set.range u) = _
    rw [← Nat.card_congr (Equiv.ofInjective u h), Nat.card_prod, Nat.card_zmod, sq]
  have eq := u.range.card_mul_index
  rw [r, size, mul_pow] at eq
  have h := u.range.nsmul_index_mem P
  rw [Nat.eq_of_mul_eq_mul_left (by positivity) eq] at h
  obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp h
  rw [smul_comm, ← hz]
  exact (Torsion.combination B z).property

variable [Modulus p] {A : K p}

private theorem same_x {P Q : Points A} {U : Other A}
    (a : Dual.Lift P U) (b : Dual.Lift Q U) : X P = X Q := by
  have h4 : (4 : K p) ≠ 0 := by
    rw [show (4 : K p) = 2 ^ 2 by ring]
    exact pow_ne_zero _ (Modulus.odd p)
  exact mul_left_cancel₀ h4 (mul_right_cancel₀ a.2.1 (a.2.2.symm.trans b.2.2))

private theorem repeat_x (period : Period c b) (reg : A ^ 2 ≠ 4)
    (target : ∀ U : Other A, (2 ^ f * c : Nat) • U = 0)
    (P : Points A) (fin : (2 ^ b : Nat) • (2 ^ f : Nat) • (2 : Nat) • P ≠ 0) :
    let Q := (2 ^ f : Nat) • (2 : Nat) • P
    (2 ^ b : Nat) • Q = Q ∨ (2 ^ b : Nat) • Q = -Q := by
  have h : (2 ^ f : Nat) • (2 : Nat) • P ≠ 0 := by
    intro z
    exact fin (by rw [z, nsmul_zero])
  have g : (2 : Nat) • P ≠ 0 := by
    intro z
    exact h (by rw [z, nsmul_zero])
  have sq : IsSquare (X ((2 : Nat) • P)) := by
    by_contra ns
    exact not_double ns ⟨P, rfl⟩
  obtain ⟨U, a⟩ := Dual.lift reg g sq
  have l := Dual.iterate a f h
  have r := Dual.iterate l b fin
  have fix : (2 ^ b : Nat) • (2 ^ f : Nat) • U = (2 ^ f : Nat) • U := by
    obtain ⟨k, hk⟩ := period.fixed
    have pos : 0 < (2 : Nat) ^ b := by positivity
    have e : 2 ^ b = k * c + 1 := by rw [Nat.mul_comm k]; omega
    rw [e, add_smul, one_smul, mul_smul, ← mul_smul c, Nat.mul_comm c, target,
      nsmul_zero, zero_add]
  rw [fix] at r
  exact (x_equal fin h).mp (same_x r l)

/-- The quotient exponent rules out an extra odd factor in the source. -/
theorem exponent_of_quotient (period : Period c b) (odd : Odd c) (reg : A ^ 2 ≠ 4)
    (B : SIDH.Basis (Points A) (2 ^ f)) (size : Nat.card (Points A) = (2 ^ f * c) ^ 2)
    (target : ∀ U : Other A, (2 ^ f * c : Nat) • U = 0) (P : Points A) :
    (2 ^ f * c : Nat) • P = 0 := by
  rw [Nat.mul_comm, mul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero]
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (residual B size P)
  by_cases z : (2 ^ b : Nat) • (2 ^ f : Nat) • (2 : Nat) • P = 0
  · rw [smul_comm (2 ^ f : Nat), ← mul_smul, ← pow_succ] at z
    have co := ((Nat.coprime_two_right.mpr odd).pow_left 2).pow_right (b + 1)
    have g := Nat.dvd_gcd dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr z)
    rw [co.gcd_eq_one] at g
    exact g.trans (one_dvd _)
  rcases repeat_x period reg target P z with h | h
  · apply dvd_trans (Nat.dvd_gcd dvd _) period.same
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, Nat.mul_comm 2, mul_smul,
      smul_comm (2 : Nat), sub_nsmul _ (show 1 ≤ (2 : Nat) ^ b from Nat.one_le_pow _ _ (by decide)), h,
      one_smul, add_neg_cancel]
  · apply dvd_trans (Nat.dvd_gcd dvd _) period.opposite
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, Nat.mul_comm 2, mul_smul,
      smul_comm (2 : Nat), add_smul, one_smul, h, neg_add_cancel]

end SQIsign.Base
