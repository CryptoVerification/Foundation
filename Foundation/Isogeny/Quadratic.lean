module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Quadratic fields for public isogeny parameters

The modulus is a certified prime congruent to three modulo four.
Keeping the two components explicit makes arithmetic and byte-level
parameter checks use the same representation.
-/

@[expose] public section

namespace Isogeny

/-- Characteristic of one of the public quadratic fields. -/
class Modulus (p : Nat) : Prop where
  /-- Prime order of the ground field. -/
  prime : p.Prime
  /-- Minus one is a nonsquare. -/
  residue : p % 4 = 3

/-- Quadratic extension of the base field, with basis 1 and i. -/
abbrev K (p : Nat) := QuadraticAlgebra (ZMod p) (-1) 0

namespace Modulus

variable (p : Nat) [m : Modulus p]

/-- The public primality certificate supplies the field structure. -/
scoped instance fact : Fact p.Prime := ⟨m.prime⟩

/-- Irreducibility of X²+1. -/
scoped instance nonsquare : Fact (∀ r : ZMod p, r ^ 2 ≠ -1 + 0 * r) := by
  constructor
  intro r h
  rw [zero_mul, add_zero] at h
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one h m.residue

/-- The extension has the prescribed characteristic. -/
scoped instance characteristic : CharP (K p) p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (K p)) p m.prime.ne_zero

theorem odd : (2 : K p) ≠ 0 := by
  have h := m.residue
  change ((2 : Nat) : K p) ≠ 0
  rw [Ne, CharP.cast_eq_zero_iff (K p) p]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

omit m in
/-- The field has two independently represented coefficients. -/
scoped instance finite [NeZero p] : Fintype (K p) :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm

theorem order : Fintype.card (K p) = p ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _), Fintype.card_prod, ZMod.card, sq]

end Modulus
end Isogeny
