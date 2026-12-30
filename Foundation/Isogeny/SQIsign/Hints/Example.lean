module

public import Foundation.Isogeny.SQIsign.Hints.Correct
public import Foundation.Isogeny.Torsion.Count

/-!
# An end-to-end check over the field with 49 elements

This arithmetic example exhibits an actual sign change at lower
precision. Both rational groups and the counter search are certified.
-/

@[expose] public section

namespace SQIsign.Hints.Example

open Isogeny Modulus WeierstrassCurve.Affine

/-- The small field is for functional tests only. -/
scoped instance prime : Modulus 7 := ⟨by decide, by decide⟩

/-- The nonzero Montgomery coefficient of the example. -/
abbrev A : K 7 := 1

private theorem reg : A ^ 2 ≠ 4 := by decide +kernel

private def P : Points A :=
  .some ⟨4, 6⟩ 1 (nonsingular reg (by decide +kernel))

private def Q : Points A :=
  .some ⟨2, 1⟩ ⟨1, 1⟩ (nonsingular reg (by decide +kernel))

private def L : Other A :=
  .some ⟨6, 2⟩ ⟨0, 1⟩ (Dual.nonsingular reg (by decide +kernel))

private def R : Other A :=
  .some ⟨3, 5⟩ ⟨6, 1⟩ (Dual.nonsingular reg (by decide +kernel))

set_option maxRecDepth 16000 in
private def pair : SIDH.Basis (Points A) 8 := by
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · apply Torsion.independent (Or.inl rfl) 2 <;> decide +kernel

set_option maxRecDepth 16000 in
private def other : SIDH.Basis (Other A) 8 := by
  refine ⟨L, R, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · apply Torsion.independent (Or.inl rfl) 2 <;> decide +kernel

private theorem count {G : Type} [AddCommGroup G] [Finite G]
    (h : Nat.card G ≤ 99) (B : SIDH.Basis G 8) :
    Nat.card G = 64 ∧ ∀ P : G, (8 : Nat) • P = 0 := by
  have dvd := AddSubgroup.card_dvd_of_injective _ (Torsion.coordinates_injective B)
  rw [Nat.card_prod, Nat.card_zmod] at dvd
  have size : Nat.card G = 64 := Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' dvd (by omega)
  have bij : Function.Bijective (Torsion.coordinates B) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨Torsion.coordinates_injective _, ?_⟩
    rw [Nat.card_prod, Nat.card_zmod, size]
  refine ⟨size, fun P => ?_⟩
  obtain ⟨z, rfl⟩ := bij.surjective P
  exact (Torsion.combination B z).property

private theorem scale {x y : K 7} (h : (dual A).model.toAffine.Nonsingular x y) :
    (curve A).Nonsingular (3 * x) (⟨0, 6⟩ * y) := by
  have he := Dual.equation_iff.mp h.1
  apply nonsingular reg
  rw [mul_pow, he, show (⟨0, 6⟩ : K 7) ^ 2 = -1 by decide +kernel, rhs]
  have h7 : (7 : K 7) = 0 := by decide +kernel
  unfold A
  linear_combination (-4 * x ^ 3 - x ^ 2) * h7

private def inject : Other A → Points A
  | .zero => 0
  | .some _ _ h => .some _ _ (scale h)

private theorem injective : Function.Injective inject := by
  intro U V e
  cases U with
  | zero => cases V <;> first | rfl | contradiction
  | some x y h =>
    cases V with
    | zero => contradiction
    | some u v k =>
      rw [inject, inject, Point.some.injEq] at e
      have e1 := mul_left_cancel₀ (by decide +kernel : (3 : K 7) ≠ 0) e.1
      have e2 := mul_left_cancel₀ (by decide +kernel : (⟨0, 6⟩ : K 7) ≠ 0) e.2
      subst u v
      rfl

/-- All group hypotheses verified for this curve and its quotient. -/
theorem maximal : Maximal A 2 1 := by
  have : Finite (Points A) := Torsion.finite A
  have : Finite (Other A) := Finite.of_injective _ injective
  have bound : Nat.card (Points A) ≤ 99 := by
    have h := Torsion.point_bound A
    rw [Modulus.order] at h
    exact h
  obtain ⟨size, kill⟩ := count bound pair
  have second := count ((Nat.card_le_card_of_injective _ injective).trans bound) other
  exact ⟨reg, size, kill, second.2, rfl, ⟨0, rfl⟩, le_rfl⟩

theorem ready : Ready A 2 1 2 :=
  ⟨maximal, by decide +kernel, by decide +kernel⟩

/-- A change of relative sign at three bits of precision occurs for this byte. -/
theorem sign_change :
    (toHint A 3 0).map (fun z => (affine z.1.s, Wire.hintValue z.2)) = some (⟨3, 3⟩, 5) ∧
    (toHint A 3 2).map (fun z => (affine z.1.s, Wire.hintValue z.2)) = some (⟨0, 6⟩, 5) := by
  decide +kernel

/-- The verifier computes the unique normalized triple at two bits. -/
theorem read :
    (fromHint A 2 (Wire.unpack 5)).map (fun z => (affine z.r, affine z.s, affine z.d)) =
      some (⟨5, 0⟩, ⟨6, 0⟩, ⟨2, 5⟩) := by
  decide +kernel

/-- Same sign convention after actual byte decoding, at precision two. -/
theorem agreement :
    ∃ (U V : Triple 7) (v : Wire.Hint),
      toHint A 3 2 = some (U, v) ∧ fromHint A 2 v = some V ∧
      fromBytes A 2 (Wire.hint.write v) = some V ∧ Compatible maximal.regular 3 2 U V :=
  ready.reduced (j := 2) (i := 1) le_rfl (by decide)

/-- The zero sentinel repeats the search, independently of the overflowing flag. -/
theorem overflow (b : Bool) (h : Nat) (large : 128 ≤ h) :
    fromHint A 2 (issue b h) = fromHint A 2 (Wire.unpack 5) := by
  rw [issue, dif_neg (not_lt.mpr large)]
  unfold fromHint
  apply congrArg (Option.map _)
  decide +kernel

/-- Separate arithmetic test of the non-square branch, with no group assumption. -/
theorem nonsquare_branch :
    let a : K 7 := ⟨1, 2⟩
    flag a = false ∧ search a = some 1 ∧ recover a (Wire.unpack 2) = some (a, 1) := by
  decide +kernel

end SQIsign.Hints.Example
