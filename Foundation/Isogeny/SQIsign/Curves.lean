module

public import Foundation.Isogeny.Quadratic
public import Foundation.Isogeny.CGL.Hasse
public import Foundation.Isogeny.SQIsign.Parameters
public import Foundation.SQIsign.Curve

/-!
# Supersingular coefficient spaces for SQIsign

Construct the quadratic field and certify the actual starting curve y²=x³+x
from the Hasse coefficient. No point enumeration or trace axiom is needed.
-/

@[expose] public section

namespace SQIsign

open Isogeny Polynomial
open scoped Isogeny.Modulus Classical
noncomputable section

namespace Field

variable {p : Nat} [m : Modulus p]

/-- All admissible Montgomery coefficients for this characteristic. -/
abbrev Curve (p : Nat) [Modulus p] :=
  {a : K p // a ^ 2 ≠ 4 ∧ p ∣ affineCount a}

/-- The parameterized coefficient space is an instance of the game's coordinates. -/
def coordinates (p : Nat) [Modulus p] : Coordinates (Curve p) p where
  K := K p
  order := Modulus.order _
  odd := Modulus.odd _
  coefficient := ⟨Subtype.val, Subtype.val_injective⟩
  regular a := a.property.1
  supersingular a := a.property.2

private theorem odd_coeff {F : Type} [Field F] {n : Nat} (odd : n % 2 = 1) :
    (((X : F[X]) ^ 2 + C 1) ^ n).coeff n = 0 := by
  rw [add_pow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have ne : n ≠ 2 * i := by omega
  simp only [← pow_mul, ← C_pow, coeff_mul_natCast, coeff_mul_C, coeff_X_pow, if_neg ne,
    zero_mul]

theorem zero_count (p : Nat) [m : Modulus p] : p ∣ affineCount (0 : K p) := by
  let E : CGL.Curve (K p) := ⟨0, 1⟩
  let n := p / 2
  have hm := m.residue
  have hp : ringChar (K p) = p := ringChar.eq _ _
  have hn : ringChar (K p) = 2 * n + 1 := by unfold n; omega
  have card : Fintype.card (K p) = ringChar (K p) ^ 2 := by rw [hp, Modulus.order]
  have h := CGL.trace_norm E hn card (X * (X ^ 2 + C 1)) 0
    (natDegree_mul_le.trans (by
      rw [natDegree_X]
      have h := natDegree_add_le ((X : (K p)[X]) ^ 2) (C 1)
      rw [natDegree_X_pow, natDegree_C] at h
      omega)) (by intro x; simp [CGL.Curve.rhs, E])
  rw [mul_pow, two_mul, coeff_X_pow_mul, odd_coeff (by unfold n; omega), zero_mul] at h
  have div := (CharP.intCast_eq_zero_iff (K p) p E.trace).mp h
  have count : E.count = affineCount (0 : K p) := by
    unfold CGL.Curve.count affineCount
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have eq : E.rhs z.1 = z.1 ^ 3 + 0 * z.1 ^ 2 + z.1 := by
      simp only [E, CGL.Curve.rhs]
      ring
    rw [eq]
  rw [CGL.Curve.trace, count, Modulus.order, add_sub_add_right_eq_sub] at div
  have hd : (p : ℤ) ∣ ((p ^ 2 : Nat) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by decide : 2 ≠ 0)
  exact Int.natCast_dvd_natCast.mp ((dvd_sub_right hd).mp div)

/-- The starting supersingular curve over the concrete quadratic field. -/
def origin (p : Nat) [Modulus p] : Curve p :=
  ⟨0, by
    rw [zero_pow (by decide : 2 ≠ 0), show (4 : K p) = 2 * 2 by ring]
    exact (mul_ne_zero (Modulus.odd p) (Modulus.odd p)).symm, zero_count p⟩

instance inhabited (p : Nat) [Modulus p] : Inhabited (Curve p) := ⟨origin p⟩

/-- Public parameters supply all three field instances. -/
instance first : Modulus levelI.p := ⟨Parameters.validI.prime, by decide +kernel⟩
/-- Public category III field. -/
instance third : Modulus levelIII.p := ⟨Parameters.validIII.prime, by decide +kernel⟩
/-- Public category V field. -/
instance fifth : Modulus levelV.p := ⟨Parameters.validV.prime, by decide +kernel⟩

end Field
end
end SQIsign
