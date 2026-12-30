module

public import Foundation.Isogeny.SQIsign.Hints.Correct
public import Foundation.Isogeny.Torsion.Product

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

/-- All group hypotheses verified for this curve and its quotient. -/
theorem maximal : Maximal A 2 1 := by
  have bound : Fintype.card (K 7) * 2 + 1 < 2 * 8 ^ 2 := by
    rw [Modulus.order]
    decide
  have size := Torsion.card_of_basis (curve A) rfl rfl pair bound
  have second := Torsion.card_of_basis (dual A).model.toAffine rfl rfl other bound
  exact ⟨reg, size, (Torsion.annihilator pair size _).mpr dvd_rfl,
    (Torsion.annihilator other second _).mpr dvd_rfl, rfl, ⟨0, rfl⟩, le_rfl⟩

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
