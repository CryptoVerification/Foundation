module

public import Foundation.Crypto.Semantics.Asymptotic.AdvantageBound

/-!
# Pointwise comparison of losses

Order losses by their action on every security parameter and advantage. A fixed additive charge
is incurred once for a shared outer transformation and twice when that transformation is applied
independently to two branches.
-/

@[expose] public section

open scoped ENNReal

namespace AdvantageBound

instance : PartialOrder AdvantageBound := PartialOrder.lift eval (by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ e
  change f = g at e
  cases e
  rfl)

theorem le_iff (f g : AdvantageBound) : f ≤ g ↔ ∀ n x, f.eval n x ≤ g.eval n x := Iff.rfl

theorem eq_iff (f g : AdvantageBound) : f = g ↔ ∀ n x, f.eval n x = g.eval n x := by
  constructor
  · rintro rfl n x
    rfl
  · intro h
    exact le_antisymm (fun n x => (h n x).le) (fun n x => (h n x).ge)

theorem comp_mono {f g r s : AdvantageBound} (outer : f ≤ g) (inner : r ≤ s) :
    f.comp r ≤ g.comp s :=
  fun n x => (outer n (r.eval n x)).trans (g.monotone n (inner n x))

theorem wrap_mono (f : AdvantageBound) {r s : AdvantageBound} (inner : r ≤ s) :
    f.comp r ≤ f.comp s := comp_mono le_rfl inner

/-- A statement about sums is an extra obligation beyond monotonicity. -/
def Subadditive (f : AdvantageBound) : Prop :=
  ∀ n x y, f.eval n (x + y) ≤ f.eval n x + f.eval n y

theorem affine_split (a : Nat → Nat) (δ : Nat → ℝ≥0∞) (n : Nat) (x y : ℝ≥0∞) :
    (affine a δ).eval n x + (affine a δ).eval n y =
      (affine a δ).eval n (x + y) + δ n := by
  simp only [affine, mul_add]
  ac_rfl

theorem affine_subadditive (a : Nat → Nat) (δ : Nat → ℝ≥0∞) :
    (affine a δ).Subadditive := by
  intro n x y
  rw [affine_split]
  exact le_add_right le_rfl

theorem affine_zero_add (a : Nat → Nat) (n : Nat) (x y : ℝ≥0∞) :
    (affine a 0).eval n (x + y) = (affine a 0).eval n x + (affine a 0).eval n y := by
  rw [affine_split]
  exact (add_zero _).symm

theorem affine_add_iff {a : Nat → Nat} {δ : Nat → ℝ≥0∞} {n : Nat} {x y : ℝ≥0∞}
    (finite : (affine a δ).eval n (x + y) ≠ ⊤) :
    (affine a δ).eval n (x + y) = (affine a δ).eval n x + (affine a δ).eval n y ↔
      δ n = 0 := by
  rw [affine_split]
  constructor
  · intro h
    exact (ENNReal.add_right_inj finite).mp (h.symm.trans (add_zero _).symm)
  · intro h
    rw [h, add_zero]

end AdvantageBound
