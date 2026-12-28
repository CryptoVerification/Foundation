module

public import Foundation.Examples.MultiAssumption
public import Foundation.Machine.ResourceSecurity

/-!
# A concrete resource class for native observations

A concrete resource class as a native object of the typed logic.
The profile is fixed by the object. Each witness must meet both stopping
and input-length bounds, and must realize the same family at that fuel.
-/

@[expose] public section

namespace CryptoLogic.MultiExamples

open Machine Machine.Examples General.Backends
open scoped ENNReal

def resourceObject {P : CryptoGoal} (J : MachineAdversaryInterface.{0, 0, 0} P)
    (R : ResourceBounds) : General.SecurityObject.{0, 0} system Kind.native where
  goal := P
  execution := {
    Resources := Unit
    ExecutesWithin := fun F p _ =>
      (∀ input, HaltsWithin p input (R.steps input.length)) ∧
      ∀ n request, (J.machineInput n (F n) request).length ≤ R.inputLength n
    Realizes := fun F A p _ => J.Realizes F p R.steps A }
  adversaries := J.resourceClass R
  represented := by
    rintro F A ⟨p, hp, hsize, hr⟩
    exact ⟨p, (), ⟨hp, hsize⟩, hr⟩

theorem resource_bounded_iff {P : CryptoGoal} (J : MachineAdversaryInterface.{0, 0, 0} P)
    (R : ResourceBounds) (F : InstanceFamily P) (ε : Nat → ℝ≥0∞) :
    (resourceObject J R).Bounded F ε ↔ J.ResourceSecure R F ε := Iff.rfl

def twoStepResources : ResourceBounds := ⟨fun _ => 2, fun n => n + 5⟩

abbrev protocol := ThreeGames.interface firstGame lastGame

noncomputable def randomFamily :=
  protocol.realizeFamily (fun _ => ()) randomOutputBit twoStepResources.steps

noncomputable def twoStepWitness :
    (resourceObject protocol twoStepResources).Witness (fun _ => ()) randomFamily :=
  ⟨randomOutputBit, (), ⟨randomOutputBit_haltsWithin_any,
      (inputSize firstGame lastGame (fun _ => ())).length_le⟩,
    rfl, ⟨randomOutputBit, randomOutputBit_haltsWithin_any,
      (inputSize firstGame lastGame (fun _ => ())).length_le, rfl⟩⟩

theorem randomOutput_within : protocol.Within twoStepResources (fun _ => ()) randomFamily :=
  twoStepWitness.admissible

/-- Increasing fuel preserves the represented adversary, as well as halting. -/
theorem larger_profile :
    protocol.Within ⟨fun _ => 10, fun n => n + 8⟩ (fun _ => ()) randomFamily := by
  apply randomOutput_within.mono
  exact ⟨by intro m; change 2 ≤ 10; decide,
    by intro n; dsimp [twoStepResources]; omega⟩

theorem twoStep_polynomial : twoStepResources.Polynomial :=
  ⟨PolynomiallyBounded.const 2,
    PolynomiallyBounded.id.add (PolynomiallyBounded.const 5)⟩

/-- A time budget cannot compensate for a protocol input that is too long. -/
theorem too_short (steps : Nat → Nat)
    (A : AdversaryFamily (ThreeGames.goal firstGame lastGame) (fun _ => ())) :
    ¬ (resourceObject protocol ⟨steps, fun n => n + 4⟩).adversaries.admissible (fun _ => ()) A := by
  rintro ⟨p, _, hSize, _⟩
  have h := hSize 0 false
  erw [MachineAdversaryInterface.machineInput_length] at h
  simp [protocol, ThreeGames.interface, FiniteBitEncoding.unit, FiniteBitEncoding.bool] at h

end CryptoLogic.MultiExamples
