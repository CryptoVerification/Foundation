module

public import Foundation.Isogeny.CGL.Darts
public import Foundation.Isogeny.CGL.Security
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic test of the binary walk over the field with 169 elements

A tiny field permits a complete torsion certificate with three entries.
This exercises the formulas and graph semantics and makes no security claim.
-/

@[expose] public section

namespace CGL.Example

/-- The field with i² = 2 over the integers modulo 13. -/
abbrev K := QuadraticAlgebra (ZMod 13) 2 0

/-- Primality of the base characteristic. -/
scoped instance prime : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Irreducibility of the defining quadratic. -/
scoped instance nonsquare : Fact (∀ r : ZMod 13, r ^ 2 ≠ 2 + 0 * r) := ⟨by decide⟩

/-- Enumerate the two independent coefficients. -/
scoped instance finite : Fintype K :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm

/-- The field has characteristic 13. -/
scoped instance characteristic : CharP K 13 :=
  CharP.of_ringHom_of_ne_zero (algebraMap (ZMod 13) K) 13 (by decide)

theorem order : Fintype.card K = ringChar K ^ 2 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _), Fintype.card_prod, ZMod.card,
    ringChar.eq K 13]
  rfl

private def α : K := ⟨7, 4⟩
private def β : K := ⟨7, 9⟩
private def γ : K := ⟨8, 0⟩

private theorem factor (u : K) : hasse 3 u = (u - α) * (u - β) * (u - γ) := by
  have s : α + β + γ = -30 := by decide
  have p : α * β + β * γ + γ * α = 90 := by decide
  have t : α * β * γ = -20 := by decide
  norm_num [hasse, Finset.sum_range_succ, Nat.choose]
  linear_combination u ^ 2 * s - u * p + t

/-- Public kernel ordering. Values on the complement of the three darts
have no bearing on any valid execution. -/
def select (u : K) : K :=
  if u = ⟨7, 4⟩ then ⟨1, 9⟩ else if u = ⟨7, 9⟩ then ⟨1, 4⟩ else ⟨6, 3⟩

theorem parameters : Parameters (fromDart select) := by
  apply of_darts (k := 3) (ringChar.eq K 13) (by rw [ringChar.eq K 13]) order
  intro u h
  rw [factor, mul_eq_zero, mul_eq_zero] at h
  simp only [sub_eq_zero] at h
  rcases h with (rfl | rfl) | rfl <;> decide

/-- A marked curve over the prime subfield. -/
def start : Curve K := ⟨8, 8⟩

theorem valid : Valid start := by
  rw [valid_iff (k := 3) (ringChar.eq K 13) order start
    (by constructor <;> decide), factor]
  have h : start.dart = γ := (div_eq_iff (by decide : start.b ≠ 0)).mpr (by decide)
  rw [h, sub_self, mul_zero]

/-- One example of the streaming hash, valid for messages of arbitrary length. -/
def evaluate (m : List Bool) : K := hash (fromDart select) start m

theorem walk (m : List Bool) :
    Walk start.digest none (path (fromDart select) start m) (evaluate m) :=
  parameters.correct valid m none (Or.inl rfl)

theorem distinct : (choose (fromDart select) start false).dart ≠
    (choose (fromDart select) start true).dart :=
  parameters.bit_injective valid |>.ne (by decide)

end CGL.Example
