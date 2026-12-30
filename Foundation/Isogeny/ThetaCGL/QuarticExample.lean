module

public import Foundation.Isogeny.ThetaCGL.QuarticSecurity
public import Foundation.Isogeny.ThetaCGL.Example
import Mathlib.Tactic.FieldSimp

/-!
# Checking all fourth-root calls in characteristic seven
-/

@[expose] public section

namespace ThetaCGL.Example

/-- Enumerated fourth-root convention for the test field. -/
def fourth (x : K) : K := (elements.find? fun y => decide (y ^ 4 = x)).getD 0

/-- Primitive fourth root of unity. -/
def imag : K := ⟨0, 1⟩

private theorem root_ok {x : K} (h : ∃ y, y ^ 4 = x) : fourth x ^ 4 = x := by
  unfold fourth
  cases he : elements.find? (fun y => decide (y ^ 4 = x)) with
  | none =>
    obtain ⟨y, hy⟩ := h
    exact False.elim ((List.find?_eq_none.mp he y (full y)) (decide_eq_true hy))
  | some y =>
    have ht := List.find?_some he
    exact of_decide_eq_true ht

theorem quartic : Quartic.Parameters fourth imag := by
  refine ⟨parameters.odd, order, by decide, ?_⟩
  intro t s ok
  have hv := valid_move parameters.odd ok.2.2 (legendre_roots _ _).value
  rw [ok.1.quotient] at hv
  have he := (classify _ _ (mul_ne_zero ok.2.1 (ok.1.scale parameters.nonzero)) hv.1).mp hv
  obtain ⟨y, hy⟩ : ∃ y : K, y ^ 4 = 1 - normalize t ^ 4 := by
    rcases he with he | he | he
    · exact ⟨2, by rw [he]; decide⟩
    · exact ⟨⟨2, 2⟩, by rw [he]; decide⟩
    · exact ⟨3, by rw [he]; decide⟩
  apply root_ok
  refine ⟨t.1 * y, ?_⟩
  rw [mul_pow, hy, normalize, radicand, plus, minus]
  have := ok.1.1
  field_simp
  ring

/-- Identical normalized outputs for all block sequences in this field. -/
theorem comparison (m : List Quartic.Block) :
    hash (Quartic.square fourth) initial (Quartic.translate fourth imag initial 1 m) =
      Quartic.hash fourth imag initial m := by
  simpa only [Quartic.scale, one_mul, Prod.mk.eta] using quartic.refinement valid one_ne_zero m

end ThetaCGL.Example
