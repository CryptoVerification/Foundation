module

public import Foundation.QROM.Hiding

/-!
# Measuring a uniformly selected query address

Sample one of q+1 positions and stop just before that query. The extra slot
and positions beyond termination return none, so zero queries are allowed.
Only unconditional prefix weights enter the distribution.
-/

@[expose] public section

namespace QROM.Program

open FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {I W M Sig : Type} {b : Nat} [Fintype I] [Fintype W]
    (H : I → BitVec b) (side : M → PMF Sig)

/-- Weight of a single address. -/
def atInput (p : Program I b W M Sig) (ψ : Basis I b W → ℂ) (i : I) :=
  exposure H side (fun x => decide (x = i)) p ψ

private theorem split_mass {D : Type} [Fintype D] (t : D ↪ I) (mark : I → Bool)
    (ok : ∀ i, mark i = true ↔ ∃ d, t d = i) (ψ : Basis I b W → ℂ) :
    mass (project (mark ∘ Prod.fst) true ψ) =
      ∑ d, mass (project ((fun x => decide (x = t d)) ∘ Prod.fst) true ψ) := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : mark z.1 = true
  · obtain ⟨d, hd⟩ := (ok _).mp h
    rw [Finset.sum_eq_single d]
    · simp [project, h, hd]
    · intro y _ ne
      have e : z.1 ≠ t y := fun eq => ne (t.injective (eq.symm.trans hd.symm))
      simp [project, e]
    · simp
  · have he (d : D) : z.1 ≠ t d := fun e => h ((ok _).mpr ⟨d, e.symm⟩)
    simp [project, h, he]

theorem exposure_split {D : Type} [Fintype D] (t : D ↪ I) (mark : I → Bool)
    (ok : ∀ i, mark i = true ↔ ∃ d, t d = i)
    (p : Program I b W M Sig) (ψ : Basis I b W → ℂ) :
    p.exposure H side mark ψ = ∑ d, p.atInput H side ψ (t d) := by
  unfold atInput
  induction p generalizing ψ with
  | submit => simp [exposure]
  | gate g k ih => exact ih _
  | query k ih =>
    simp only [exposure, Finset.sum_add_distrib, ih, split_mass t mark ok]
  | measure l k ih =>
    simp only [exposure, ih]
    rw [Finset.sum_comm]
  | draw μ k ih | sign _ k ih => simp only [exposure, ih, mean_sum]

variable (p : Program I b W M Sig) (idle : Basis I b W) (q : Nat) (hq : p.Queries q)

/-- The total is at most one, with slack for dummy positions. -/
def weightAt (i : I) : ℝ≥0∞ := ((q + 1 : Nat) : ℝ≥0∞)⁻¹ * p.atInput H side (ket idle) i

include hq in
theorem sum_weightAt : ∑ i, p.weightAt H side idle q i ≤ 1 := by
  unfold weightAt
  rw [← Finset.mul_sum]
  have e := exposure_split H side (Function.Embedding.refl I)
    (fun _ => true) (by intro i; simp) p (ket idle)
  simp only [Function.Embedding.refl_apply] at e
  rw [← e]
  have h := p.exposure_le H side (fun _ => true) q hq (ket idle)
  rw [mass_ket, mul_one] at h
  apply (mul_le_mul_right (h.trans (Nat.cast_le.mpr (Nat.le_succ q))) _).trans
  exact (ENNReal.inv_mul_cancel (by simp) (by simp)).le

/-- A subprobability completed with an explicit failure outcome. -/
def measured (h : p.Queries q) : PMF (Option I) :=
  PMF.ofFintype (fun i => Option.elim i (1 - ∑ x, p.weightAt H side idle q x)
    (p.weightAt H side idle q)) (by
      rw [Fintype.sum_option]
      exact tsub_add_cancel_of_le (sum_weightAt H side p idle q h))

/-- Exact coupling of measured-query success and exposure. -/
theorem measured_eq (i : I) : ((q + 1 : Nat) : ℝ≥0∞) * p.measured H side idle q hq (some i) =
    p.atInput H side (ket idle) i := by
  change _ * p.weightAt H side idle q i = _
  rw [weightAt, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

end
end QROM.Program
