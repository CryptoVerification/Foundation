module

public import Foundation.Isogeny.SQIsign.Base.Precision
public import Foundation.Isogeny.Torsion.Count
import Mathlib.Data.Nat.ModEq

/-!
# Determining the starting cardinality without enumerating the field

Supersingularity fixes the count modulo the characteristic. An independent
two-power basis fixes it modulo the square of its order. For SQIsign the
product of these coprime moduli exceeds the entire range of possible counts.
-/

@[expose] public section

namespace SQIsign.Base

open Isogeny Isogeny.Modulus Hints WeierstrassCurve.Affine
open scoped Classical

variable {p : Nat} [m : Modulus p]

private def affine (A : K p) := Finset.univ.filter (fun z : K p × K p =>
  z.2 ^ 2 = z.1 ^ 3 + A * z.1 ^ 2 + z.1)

private theorem member {A x y : K p} (reg : A ^ 2 ≠ 4) :
    (x, y) ∈ affine A ↔ (curve A).Nonsingular x y := by
  have := Hints.elliptic reg
  rw [← equation_iff_nonsingular, equation]
  simp only [affine, Finset.mem_filter, Finset.mem_univ, true_and, rhs]
  rw [show x * (x ^ 2 + A * x + 1) = x ^ 3 + A * x ^ 2 + x by ring]

private def enumeration (A : K p) (reg : A ^ 2 ≠ 4) :
    Points A ≃ Option (affine A) where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), (member reg).mpr h⟩
  invFun
    | none => 0
    | some ⟨(x, y), h⟩ => .some x y ((member reg).mp h)
  left_inv P := by cases P <;> rfl
  right_inv Q := by rcases Q with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

theorem count_eq (A : K p) (reg : A ^ 2 ≠ 4) :
    Nat.card (Points A) = affineCount A + 1 := by
  rw [Nat.card_congr (enumeration A reg), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_coe]
  unfold affineCount affine
  congr 3

theorem maximal {A : K p} {n : Nat} [NeZero n] (reg : A ^ 2 ≠ 4)
    (ss : p ∣ affineCount A) (B : SIDH.Basis (Points A) n) (dvd : n ∣ p + 1)
    (range : p ^ 2 * 2 + 1 < p * n ^ 2) (upper : (p + 1) ^ 2 < p * n ^ 2) :
    Nat.card (Points A) = (p + 1) ^ 2 := by
  have h : Nat.card (Points A) ≤ p ^ 2 * 2 + 1 := by
    rw [← Modulus.order p]
    exact Torsion.point_bound A
  have co : p.Coprime n :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)).of_dvd_right dvd
  have first : Nat.card (Points A) ≡ (p + 1) ^ 2 [MOD p] := by
    rw [count_eq _ reg]
    have a : affineCount A ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr ss
    have b : p + 1 ≡ 1 [MOD p] := by simp [Nat.ModEq]
    simpa using (a.add_right 1).trans (by simpa using (b.pow 2).symm)
  have second : Nat.card (Points A) ≡ (p + 1) ^ 2 [MOD n ^ 2] := by
    have a := Nat.modEq_zero_iff_dvd.mpr (Torsion.basis_dvd B)
    exact a.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd dvd 2)).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul (co.pow_right 2)).mp ⟨first, second⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_le_of_lt h range),
    Nat.mod_eq_of_lt upper] using hboth

end SQIsign.Base
