module

public import Foundation.Isogeny.TwinDH.Game

/-!
# Simultaneous key indistinguishability via the two-user game
-/

@[expose] public section

namespace TwinDH

open GAHDH Isogeny.Hashed FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

private theorem coordinate {U V : Type} (μ : PMF U) (f : U → V) (z : U) :
    μ z ≤ μ.map f (f z) := by
  rw [PMF.map_apply]
  refine le_trans ?_ (ENNReal.le_tsum z)
  simp

variable {Id H C I G X S W : Type} [LinearOrder Id] [CommGroup G] [MulAction G X]
    {b q : Nat} (ρ : Roster H C Id)
    [Fintype H] [Fintype C] [Fintype I] [Fintype Id] [Fintype X] [Fintype W]
    [Fintype S] [Nonempty S] (x : X) (key : S → G) (extra : PMF (H → I → G))
    (A : Adversary ρ I X W b q)

/-- The probability of measuring a complete matrix address for a given pair. -/
def weight (s : H → S) (u : H → I → G) (p : Pair ρ) :=
  let g := fun i => (key (s i), u i)
  (route ρ (Twin.publish x ∘ g) (fun i j => check (entry (g i) j))).sample
    (A (Twin.publish x ∘ g)) (some (tests ρ x g p))

omit [Fintype S] [Nonempty S] in
theorem project_le (s : H → S) (p : Pair ρ) :
    mean extra (fun u => weight ρ x key A s u p) ≤ observed ρ x key (observe ρ x extra A) p s := by
  unfold observed observe
  simp only [PMF.bind_apply]
  apply mean_mono
  intro u
  let g := fun i => (key (s i), u i)
  have h := coordinate
    ((route ρ (Twin.publish x ∘ g) (fun i j => check (entry (g i) j))).sample
      (A (Twin.publish x ∘ g))) (Option.map first) (some (tests ρ x g p))
  have t : first (tests ρ x g p) = test ρ x (key ∘ s) p := first_test ρ x (key ∘ s) u p
  rw [Option.map_some, t] at h
  have eq : (fun i j => check (X := X) (entry (g i) j)) =
      fun i (j : Option I) => j.elim (check ((key ∘ s) i)) (fun k => check (u i k)) := by
    funext i j
    cases j <;> rfl
  unfold weight
  dsimp only
  rw [← eq]
  exact h

/-- First-coordinate experiment for the selected pair. -/
def experiment (p : Pair ρ) : Double Id X :=
  isolate ρ x key (observe ρ x extra A) p

theorem reduction : (game ρ x key extra A).visits ≤ ((q + 1 : Nat) : ℝ≥0∞) *
    ∑ p : Pair ρ, success ρ x key p (experiment ρ x key extra A p) := by
  simp only [experiment, ← isolate_eq, Game.visits, game, PMF.map, mean_bind, mean_pure,
    Function.comp_apply]
  rw [← mean_sum, QROM.scale]
  apply mean_mono
  intro s
  refine le_trans ?_ (mul_le_mul_right (Finset.sum_le_sum (s := Finset.univ)
    (fun p _ => project_le ρ x key extra A s p)) _)
  rw [← mean_sum, QROM.scale]
  apply mean_mono
  intro u
  let g := fun i => (key (s i), u i)
  exact ((exact_route ρ x g).visits (A (Twin.publish x ∘ g))).le

end
end TwinDH
