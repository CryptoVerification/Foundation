module

public import Foundation.Crypto.Logic.Polygraph.GameFrames
public import Foundation.Crypto.Logic.Polygraph.GameProofCategory
public import Foundation.Crypto.Semantics.TimedCategory
public import Foundation.Logic.Cartesian
public import Foundation.Oracle.Category
public import Foundation.Probability.Relation
public import Foundation.Symmetric.OneTimePad.Basic
public import Mathlib.Logic.Equiv.Bool

/-!
# Categorical products, randomness and retained inputs

Regression checks at the boundaries between logical products, fresh
randomness, support, exact comparisons and explicit resource grades.
-/

@[expose] public section

namespace Foundation.Examples.Categorical

open CategoryTheory MonoidalCategory ComonObj
open Foundation.Probability Foundation.Symmetric
open CryptoLogic.Polygraph.Experiment
open scoped ENNReal

noncomputable section

example {T : Logic.Presentation} (M : Logic.Model T) :
    Limits.PreservesFiniteProducts M.semantics := inferInstance

example {T U : Logic.Presentation} (f : Logic.Translation T U) :
    Limits.PreservesFiniteProducts f.contexts := inferInstance

example {X Y : Probability.Stoch} (f : X ⟶ Y) :
    Stoch.kleisliCatEquivalence.inverse.map (Stoch.kleisliCatEquivalence.functor.map f) = f :=
  rfl

/-- A fair bit does not commute with copying. -/
theorem fresh_bit : ¬ Deterministic (Probability.Stoch.stateEquiv Bool sampleBit) := by
  intro h
  have bad : false = true := Probability.Stoch.unique_output
    (Probability.Stoch.stateEquiv Bool sampleBit) PUnit.unit
    (PMF.mem_support_uniformOfFintype false) (PMF.mem_support_uniformOfFintype true)
  cases bad

/-- Flipping a fair bit preserves its marginal. Keeping the original bit distinguishes
the two programs, since one returns equal bits and the other returns opposite bits. -/
theorem flip_changes_joint :
    let B := Stoch.of Bool
    let coin := Stoch.stateEquiv Bool sampleBit
    let flip : B ⟶ B := Kernel.det Equiv.boolNot
    coin ≫ 𝟙 B = coin ≫ flip ∧
      coin ≫ Δ[B] ≫ (𝟙 B ⊗ₘ 𝟙 B) ≠ coin ≫ Δ[B] ≫ (𝟙 B ⊗ₘ flip) := by
  intro B coin flip
  constructor
  · rw [Category.comp_id]
    funext _
    exact (uniform_map_equiv Equiv.boolNot).symm
  · intro same
    have h : PMF.pure true = PMF.pure false :=
      (Stoch.copy_comp_eq_iff coin (𝟙 B) flip).mp same PUnit.unit true
        (PMF.mem_support_uniformOfFintype true)
    have := congrArg (fun law : PMF Bool => law true) h
    simp at this

/-- One draw shared between two outputs and two independent draws have
the same marginals, but the diagonal event separates their laws. -/
theorem shared_ne_independent :
    (Coupling.diagonal sampleBit).joint ≠ (Coupling.independent sampleBit sampleBit).joint := by
  intro h
  have hit : (false, true) ∈ (Coupling.independent sampleBit sampleBit).joint.support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨false, PMF.mem_support_uniformOfFintype false,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨true, PMF.mem_support_uniformOfFintype true, rfl⟩⟩
  rw [← h] at hit
  obtain ⟨b, _, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hit
  change (b, b) = (false, true) at eq
  cases b <;> cases eq

/-- Two messages can each be correlated with the reference. Only the
reference law must be common. The encryption uses a fresh uniform key. -/
theorem pad_reference {n : Nat} {W R : Probability.Stoch.{0}}
    (p q : W ⟶ R ⊗ Probability.Stoch.of (Bits n))
    (same : p ≫ (𝟙 R ⊗ₘ ε[Probability.Stoch.of (Bits n)]) =
      q ≫ (𝟙 R ⊗ₘ ε[Probability.Stoch.of (Bits n)])) :
    p ≫ (𝟙 R ⊗ₘ (OneTimePad.ciphertext : Probability.Stoch.of (Bits n) ⟶
        Probability.Stoch.of (Bits n))) =
      q ≫ (𝟙 R ⊗ₘ (OneTimePad.ciphertext : Probability.Stoch.of (Bits n) ⟶
          Probability.Stoch.of (Bits n))) :=
  (OneTimePad.independent n).withReference same

namespace NullInput
open GameCoherence

def game : Observed.{0} := ⟨Bool, .pure false, fun _ => True⟩
def keep : GameCoherence.Path game game := .identity game
def reset : GameCoherence.Path game game :=
  .step (Step.ofMap game game (fun _ => false) (PMF.pure_map _ _) (fun _ _ => Iff.rfl))

theorem zero : edist keep.arrow reset.arrow = 0 := by
  apply (edist_zero_iff _ _).mpr
  intro x hx
  change x ∈ (PMF.pure false).support at hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
  rfl

theorem approximate : Nonempty (GeneralApproximateGameCoherence.Cell4 keep reset 0) :=
  (approx_iff _ _ _).mpr ⟨zero.le, rfl⟩

theorem no_exact : ¬ Nonempty (GameCoherence.Cell4 keep reset) := by
  rintro ⟨h⟩
  have hk : PMF.pure true = PMF.pure false := h.sound.kernel_eq true
  have := congrArg (fun p : PMF Bool => p true) hk
  simp at this

theorem joint_observers :
    ObserverBound (fun _ => True) keep.arrow.coupling.joint reset.arrow.coupling.joint 0 :=
  ((approx_iff_observers _ _ _).mp approximate).1

end NullInput

open GameCoherence.Requirements

theorem charge_twice {V A Q B I : Type} [DecidableEq Q]
    {L : Layout V A Q B} {R : I → Relator L} {P : Q → Prop} {X : Site R P}
    (f : X ⟶ X) (b : B) (h : Site.charges f = {b}) :
    (Site.charges (f ≫ f)).card = 2 := by
  simp [Site.charges_comp, h]

open CryptoOracle

example {Q A Q' A' : Type} {X Y Z : Interface.{0, 0, 0} Q A} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Interface.Within f 2) (hg : Interface.Within g 3)
    (h : Q → CryptoOracle.Program Q' A' A) (hh : ∀ q, (h q).BoundedQueries 4) :
    Interface.Within ((Interface.expand h).map (f ≫ g)) 20 :=
  (hf.comp hg).expand h hh

example {X Y Z : Type} {f : TimedKernel X Y} {g : TimedKernel Y Z}
    (hf : TimedKernel.Within f (fun _ => 3)) (hg : TimedKernel.Within g (fun _ => 5)) (x : X) :
    Kernel.test (TimedKernel.follow f g) (fun z => z.2 ≤ 8) x = 1 :=
  (TimedKernel.within_iff_test _ _).mp (hf.follow hg (fun _ => 5) (fun _ _ _ => le_rfl)) x

end
end Foundation.Examples.Categorical
