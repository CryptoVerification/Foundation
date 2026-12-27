import Foundation.Crypto.Logic.General.QuantitativeReduction
import Foundation.Crypto.Semantics.Machine.ResourceReduction
import Foundation.Examples.ResourceSecurity

/-! A concrete guarded compiler and a halt suffix, represented by a
composite arrow. The final example keeps an additive constant in the
finite quantitative calculus. -/
namespace CryptoLogic.MultiExamples

open Machine Machine.Examples General.Backends CategoryTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/-- Interpret a resource-indexed machine proof in the chosen native
backend. Both execution obligations belong to the emitted program. -/
def quantitative {P Q : CryptoGoal} {r : Reduction P Q}
    {J : MachineAdversaryInterface.{0, 0, 0} P} {K : MachineAdversaryInterface.{0, 0, 0} Q}
    {R S : ResourceBounds} (T : r.ResourceProgramReduction J K R S) :
    General.QuantitativeReduction (resourceObject J R) (resourceObject K S) where
  reduction := r
  compiler := .primitive (.native T.compiler)
  mapWitness F A W := {
    code := T.compiler.run W.code
    resources := ()
    executes := ⟨T.halts W.code W.executes.1, T.inputLength F W.executes.2⟩
    realizes := T.realizes F A W.code W.executes.1 W.realizes
    admissible := T.mapWithin W.admissible }
  code_eq := fun _ _ _ => rfl

def guardedResources : ResourceBounds :=
  ⟨fun m => 125 * (m + 1) * (twoStepResources.steps m + 1) ^ 2,
    twoStepResources.inputLength⟩

theorem guarded_polynomial : guardedResources.Polynomial :=
  ⟨((PolynomiallyBounded.const 125).mul
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))).mul
    ((twoStep_polynomial.1.add (PolynomiallyBounded.const 1)).pow 2), twoStep_polynomial.2⟩

noncomputable def guardedResourceCertificate :
    (Reduction.id (ThreeGames.goal firstGame lastGame)).ResourceProgramReduction
      protocol protocol twoStepResources guardedResources :=
  Reduction.ResourceProgramReduction.ofSimulation
    (Reduction.MachineProgramTransformation.guarded protocol).toSimulation
    twoStepResources guardedResources
    (GuardedCompiler.rawTraceBudget_bound twoStepResources.steps)
    (fun _ h => h)

noncomputable def appendResourceCertificate (R : ResourceBounds) (poly : R.Polynomial) :
    (Reduction.id (ThreeGames.goal firstGame lastGame)).ResourceProgramReduction protocol protocol R R :=
  (appendCertificate firstGame lastGame).uniformResources R R poly.1
    (fun _ h m => le_of_eq (congrFun h m)) (fun _ h => h)

theorem guarded_within : protocol.Within guardedResources (fun _ => ()) randomFamily :=
  ((quantitative guardedResourceCertificate).mapWitness _ _ twoStepWitness).admissible

theorem guarded_halts (input : List Bool) :
    HaltsWithin (GuardedCompiler.rawCompile randomOutputBit) input
      (guardedResources.steps input.length) :=
  ((quantitative guardedResourceCertificate).mapWitness _ _ twoStepWitness).executes.1 input

#guard guardedResources.steps 0 == 1125
#guard guardedResources.steps 10 == 12375

namespace Pipeline

inductive Profile where
  | source | guarded

def resources : Profile → ResourceBounds
  | .source => twoStepResources
  | .guarded => guardedResources

theorem polynomial (X : Profile) : (resources X).Polynomial := by
  cases X with
  | source => exact twoStep_polynomial
  | guarded => exact guarded_polynomial

inductive Rule : Profile → Profile → Type where
  | guard : Rule .source .guarded
  | append (X) : Rule X X

abbrev language : General.Language system where
  Object := Profile
  machine := fun _ => Kind.native
  Unary := Rule
  unaryCompiler := fun e => match e with
    | .guard => .primitive (.native .guarded)
    | .append _ => .primitive (.native (.suffix [.halt]))
  Binary := fun _ _ _ => PEmpty
  binaryCompilers := fun e => nomatch e

abbrev parameters : Presented.Parameters language where
  Family := fun _ => Unit
  unary := fun _ _ => ()
  left := fun e => nomatch e
  right := fun e => nomatch e

abbrev singleton (X : Profile) : Presented.Context parameters :=
  Foundation.Logic.Context.singleton (T := Presented.presentation parameters) ⟨X, ()⟩

def guard : Presented.Derivation parameters (singleton .guarded) Profile.source () :=
  Presented.Derivation.transport (P := parameters) (Γ := singleton .guarded) (.primitive Rule.guard) ()
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters)
      (Γ := singleton .guarded) 0)

def append (X : Profile) : Presented.Derivation parameters (singleton X) X () :=
  Presented.Derivation.transport (P := parameters) (Γ := singleton X) (.primitive (Rule.append X)) ()
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters)
      (Γ := singleton X) 0)

def proof : Presented.Derivation parameters (singleton .guarded) Profile.source () :=
  guard.substitute (append .guarded).arrow.forest

theorem cut : proof.arrow = (append .guarded).arrow ≫ guard.arrow :=
  Foundation.Logic.Derivation.arrow_substitute _ _

theorem run (p : Program) :
    Presented.Derivation.run proof p =
      [(0, ⟨Kind.native, GuardedCompiler.rawCompile p ++ [.halt]⟩)] := by
  rw [proof, Foundation.Logic.Derivation.forest_arrow]
  rfl

noncomputable def model : General.Signature language where
  interpret := fun X => resourceObject protocol (resources X)
  unary := by
    intro X Y e
    cases e with
    | guard =>
        exact (quantitative guardedResourceCertificate).promote AdvantageBound.id_preservesNegligible
    | append X =>
        exact (quantitative (appendResourceCertificate _ (polynomial X))).promote
          AdvantageBound.id_preservesNegligible
  unary_compiler := by intro X Y e; cases e <;> rfl
  binary := fun e => nomatch e
  left_compiler := fun e => nomatch e
  right_compiler := fun e => nomatch e

noncomputable def interpretation : Presented.Interpretation parameters model where
  family := fun _ _ => ()
  unary := by
    intro X Y r F
    induction r with
    | identity => rfl
    | primitive e => cases e <;> rfl
    | seq first second hf hs =>
        change _ = (second.eval model).reduction.mapFamily
          ((first.eval model).reduction.mapFamily _)
        rw [← hf (), ← hs ()]
  left := fun e => nomatch e
  right := fun e => nomatch e

theorem emitted_witnesses :
    (interpretation.runWitnesses proof randomFamily twoStepWitness).map
      General.CertifiedOutput.emitted =
      [(0, ⟨Kind.native, GuardedCompiler.rawCompile randomOutputBit ++ [.halt]⟩)] :=
  (interpretation.runWitnesses_emitted proof _ twoStepWitness).trans (run _)

theorem bounded (ε : Nat → ℝ≥0∞)
    (h : protocol.ResourceSecure guardedResources (fun _ => ()) ε) :
    protocol.ResourceSecure twoStepResources (fun _ => ()) ε := by
  have hproof := interpretation.bounded proof (fun _ => ε) (fun _ => h)
  rw [proof, Foundation.Logic.Derivation.forest_arrow] at hproof
  exact hproof

theorem secure (h : (resourceObject protocol guardedResources).Secure (fun _ => ())) :
    (resourceObject protocol twoStepResources).Secure (fun _ => ()) :=
  interpretation.sound (Γ := singleton .guarded) (A := ⟨Profile.source, ()⟩) proof (fun _ => h)

theorem compiled_halts (input : List Bool) :
    HaltsWithin (GuardedCompiler.rawCompile randomOutputBit ++ [.halt]) input
      (guardedResources.steps input.length) := by
  let hr := ((model.unary Rule.guard).comp
    (model.unary (Rule.append .guarded))).mapWitness _ _ twoStepWitness
  exact hr.executes.1 input

end Pipeline

/-- A finite bound with constant additive error. This proof does not
assign a negligibility-preservation certificate to that error. -/
noncomputable def relaxedReduction :
    Reduction (ThreeGames.goal firstGame lastGame) (ThreeGames.goal firstGame lastGame) where
  mapInstance := fun I => I
  reduce := fun _ A => A
  loss := AdvantageBound.affine (fun _ => 2) (fun _ => (1 : ℝ≥0∞) / 8)
  advantage_le := by
    intro n I A
    let x := (ThreeGames.goal firstGame lastGame).advantage n I A
    change x ≤ 2 * x + 1 / 8
    rw [two_mul]
    exact (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0∞) ≤ x)).trans
      (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0∞) ≤ 1 / 8))

noncomputable def relaxed :
    General.QuantitativeReduction (resourceObject protocol twoStepResources)
      (resourceObject protocol guardedResources) where
  reduction := relaxedReduction
  compiler := (quantitative guardedResourceCertificate).compiler
  mapWitness := (quantitative guardedResourceCertificate).mapWitness
  code_eq := (quantitative guardedResourceCertificate).code_eq

theorem affine_bound (ε : Nat → ℝ≥0∞)
    (h : protocol.ResourceSecure guardedResources (fun _ => ()) ε) :
    protocol.ResourceSecure twoStepResources (fun _ => ()) (fun n => 2 * ε n + 1 / 8) := by
  apply (resource_bounded_iff _ _ _ _).mp
  have bound := relaxed.bounded (fun _ => ()) ε h
  simpa only [relaxed, relaxedReduction, AdvantageBound.affine, Nat.cast_ofNat] using bound

end CryptoLogic.MultiExamples
