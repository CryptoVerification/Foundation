module

public import Foundation.Probability.Kernel

/-!
# Conditional laws on the fibers of an observation

Sample the observation and then condition on its value to recover the original law.
The value assigned to an empty fiber does not affect this identity.
-/

@[expose] public section

namespace Foundation.Probability.Kernel

open scoped ENNReal

variable {X Y : Type*}

/-- The conditional law on a fiber. At observations of zero probability
the original law is used as a total extension. -/
noncomputable def conditional (p : PMF X) (f : X → Y) : Kernel Y X := by
  classical
  exact fun y => if h : y ∈ (p.map f).support then
    p.filter (f ⁻¹' {y}) (by
      obtain ⟨x, hx, hxy⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact ⟨x, hxy, hx⟩)
  else p

theorem mem_conditional {p : PMF X} {f : X → Y} {y : Y}
    (hy : y ∈ (p.map f).support) (x : X) :
    x ∈ (conditional p f y).support ↔ f x = y ∧ x ∈ p.support := by
  rw [conditional, dif_pos hy, PMF.mem_support_filter_iff]
  rfl

theorem conditional_mass (p : PMF X) (f : X → Y) (y : Y) (x : X) :
    p.map f y * conditional p f y x = (f ⁻¹' {y}).indicator p x := by
  by_cases hy : y ∈ (p.map f).support
  · rw [conditional, dif_pos hy, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
      ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, mul_comm,
      mul_assoc, ENNReal.inv_mul_cancel ((PMF.mem_support_iff _ _).mp hy)
        ((p.map f).apply_ne_top y), mul_one]
  · rw [show p.map f y = 0 from (PMF.apply_eq_zero_iff _ _).mpr hy, zero_mul]
    symm
    apply Set.indicator_apply_eq_zero.mpr
    intro hx
    apply (PMF.apply_eq_zero_iff _ _).mpr
    exact fun hs => hy ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, hs, hx⟩)

theorem bind_conditional (p : PMF X) (f : X → Y) :
    (p.map f).bind (conditional p f) = p := by
  apply PMF.ext
  intro x
  rw [PMF.bind_apply, tsum_eq_single (f x)]
  · rw [conditional_mass, Set.indicator_of_mem (show x ∈ f ⁻¹' {f x} from rfl)]
  · intro y hy
    rw [conditional_mass, Set.indicator_of_notMem (show x ∉ f ⁻¹' {y} from Ne.symm hy)]

end Foundation.Probability.Kernel
