module

public import Foundation.Crypto.Logic.Polygraph.GameCategory
public import Foundation.Crypto.Logic.Polygraph.GeneralApproximateGameCoherence
public import Foundation.Crypto.Semantics.Probability.ObserverDuality

/-!
# A total variation pseudometric on game morphisms

Input-weighted total variation is an extended pseudometric on the
game hom-sets. Agreement almost surely need not mean equality of paths
modulo exact cells. The allocated game loss is a separate coordinate.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.Experiment.GameCoherence

open Foundation.Probability CategoryTheory
open scoped ENNReal

noncomputable section

variable {X Y Z : Observed.{0}}

/-- The underlying distance ignores loss. The comparison relation below
also requires equality of the allocated losses. -/
instance homMetric (X Y : Observed.{0}) : PseudoEMetricSpace (X ⟶ Y) where
  edist f g := GeneralKernelVariation.distance X.program.eval f.kernel g.kernel
  edist_self f := GeneralKernelVariation.self _ f.kernel
  edist_comm f g := GeneralKernelVariation.symm _ f.kernel g.kernel
  edist_triangle f g h := GeneralKernelVariation.triangle _ f.kernel g.kernel h.kernel

theorem edist_comp (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    edist (f ≫ g) (f' ≫ g') ≤ edist f f' + edist g g' :=
  GeneralKernelVariation.seq X.program.eval Y.program.eval f.kernel f'.kernel
    g.kernel g'.kernel f'.preserve

theorem edist_pre (f : X ⟶ Y) (g g' : Y ⟶ Z) :
    edist (f ≫ g) (f ≫ g') ≤ edist g g' :=
  GeneralKernelVariation.pre _ _ f.kernel g.kernel g'.kernel f.preserve

theorem edist_post (f f' : X ⟶ Y) (g : Y ⟶ Z) :
    edist (f ≫ g) (f' ≫ g) ≤ edist f f' :=
  GeneralKernelVariation.post _ f.kernel f'.kernel g.kernel

theorem edist_zero_iff (f g : X ⟶ Y) :
    edist f g = 0 ↔ ∀ x ∈ X.program.eval.support, f.kernel x = g.kernel x := by
  refine ⟨GeneralKernelVariation.zero_on_support _ f.kernel g.kernel, ?_⟩
  intro h
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  by_cases hx : x ∈ X.program.eval.support
  · exact mul_eq_zero.mpr (.inr ((GeneralKernelVariation.variation_zero_iff _ _).mpr (h x hx)))
  · exact mul_eq_zero.mpr (.inl ((PMF.apply_eq_zero_iff _ _).mpr hx))

theorem edist_joint (f g : X ⟶ Y) :
    edist f g = GeneralKernelVariation.variation f.coupling.joint g.coupling.joint :=
  (GeneralKernelVariation.joint_variation X.program.eval f.kernel g.kernel).symm

theorem observer_bound (f g : X ⟶ Y) {T : Type} (observe : Kernel (X.Outcome × Y.Outcome) T)
    (event : T → Prop) :
    probabilityGap (eventProb (f.coupling.joint.bind observe) event)
      (eventProb (g.coupling.joint.bind observe) event) ≤ edist f g :=
  GeneralKernelVariation.joint_observer_bound X.program.eval f.kernel g.kernel observe event

/-- This characterization includes the finite and countably supported examples.
The error concerns comparison of paths and does not replace either path's loss. -/
theorem approx_iff (p q : Path X Y) (δ : ℝ≥0∞) :
    Nonempty (GeneralApproximateGameCoherence.Cell4 p q δ) ↔
      edist p.arrow q.arrow ≤ δ ∧ p.arrow.loss = q.arrow.loss :=
  ⟨fun ⟨c⟩ => ⟨c.sound.kernel_bound, c.sound.loss_eq⟩,
    fun ⟨h, l⟩ => ⟨.generator ⟨h, l⟩⟩⟩

/-- Observing the joint input/output law characterizes path discrepancy.
Looking only at the output marginal would lose the distinction. -/
theorem edist_observers (f g : X ⟶ Y) :
    edist f g = (ObserverSpace.allTests (X.Outcome × Y.Outcome)).distance
      f.coupling.joint g.coupling.joint :=
  (edist_joint f g).trans (ObserverSpace.unrestricted_distance _ _).symm

theorem approx_iff_observers (p q : Path X Y) (δ : ℝ≥0∞) :
    Nonempty (GeneralApproximateGameCoherence.Cell4 p q δ) ↔
      ObserverBound (fun _ => True) p.arrow.coupling.joint q.arrow.coupling.joint δ ∧
        p.arrow.loss = q.arrow.loss := by
  rw [approx_iff, edist_joint, GeneralKernelVariation.all_observers_iff]

theorem eq_iff_of_full_support (full : ∀ x, x ∈ X.program.eval.support) (f g : X ⟶ Y) :
    f = g ↔ edist f g = 0 ∧ f.loss = g.loss := by
  constructor
  · rintro rfl
    exact ⟨edist_self _, rfl⟩
  · rintro ⟨h, hl⟩
    exact Arrow.ext (funext fun x => (edist_zero_iff f g).mp h x (full x)) hl

end
end CryptoLogic.Polygraph.Experiment.GameCoherence
