module

public import Foundation.QROM.Identification

/-!
# Refreshing a family of distinct random oracle entries

Exchange the entries indexed by an injection with an independent random table.
The exchange is an involution on the product space, including empty domains.
-/

@[expose] public section

namespace Isogeny.Hashed

open Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {D I K : Type} (t : D ↪ I)

/-- Membership test for the selected addresses. -/
def marked (i : I) : Bool := decide (∃ d, t d = i)

/-- Replace exactly the selected entries. -/
def patch (H : I → K) (c : D → K) (i : I) : K :=
  if h : ∃ d, t d = i then c h.choose else H i

@[simp] theorem patch_hit (H : I → K) (c : D → K) (d : D) :
    patch t H c (t d) = c d := by
  have h : ∃ u, t u = t d := ⟨d, rfl⟩
  rw [patch, dif_pos h, t.injective h.choose_spec]

theorem patch_miss (H : I → K) (c : D → K) (i : I) (h : marked t i = false) :
    H i = patch t H c i := by
  simp [marked] at h
  simp [patch, h]

private def exchange (p : (I → K) × (D → K)) := (patch t p.1 p.2, p.1 ∘ t)

private theorem twice (p : (I → K) × (D → K)) : exchange t (exchange t p) = p := by
  apply Prod.ext
  · funext i
    by_cases h : ∃ d, t d = i
    · obtain ⟨d, rfl⟩ := h
      simp [exchange]
    · simp [exchange, patch, h]
  · funext d
    simp [exchange]

variable [Fintype I] [Fintype D] [Fintype K] [Nonempty K]

/-- Joint distribution of the public hash and the vector of challenge keys. -/
theorem refresh (f : (I → K) → (D → K) → ℝ≥0∞) :
    mean (uniform (I → K)) (fun H => f H (H ∘ t)) =
      mean (uniform (I → K)) fun H =>
        mean (uniform (D → K)) fun c => f (patch t H c) c := by
  let e : (I → K) × (D → K) ≃ (I → K) × (D → K) :=
    ⟨exchange t, exchange t, twice t, twice t⟩
  have h := congrArg (fun μ => mean μ (fun z => f z.1 (z.1 ∘ t))) (uniform_map_equiv e)
  rw [← uniform_pair] at h
  have app (p : (I → K) × (D → K)) : (e p).1 = patch t p.1 p.2 := rfl
  simp only [PMF.map, mean_bind, mean_pure, app, Function.comp_def, patch_hit,
    mean_const] at h
  exact h.symm

end
end Isogeny.Hashed
