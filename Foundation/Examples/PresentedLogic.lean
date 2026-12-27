import Foundation.Constructions.Symmetric.PRGPresented
import Foundation.Examples.PRGLogic
import Foundation.Examples.CounterWhole
import Foundation.Examples.PureLogic

/-! Executable syntax without a security interpretation, repeated assumptions,
multiple models, and preservation of whole interactive execution certificates. -/
namespace Foundation.Symmetric.PresentedExamples

open CryptoLogic.General CryptoLogic.General.Backends
open Generator
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

-- No generator, time bound, message family, or semantic signature is passed.
/-- info: true -/
#guard_msgs in
#eval LogicExamples.programs (CryptoLogic.Presented.Derivation.run
  Presented.proof Examples.testProgram) ==
  [(0, .masked false Examples.testProgram), (0, .masked true Examples.testProgram)]

-- The same proof admits two independently chosen interpretations. Both keep
-- the exact emitted code, even when their execution bounds differ.
example (G H : Generator) (t s : Nat → Nat)
    (F : InstanceFamily G.encryptionGoal) (E : InstanceFamily H.encryptionGoal)
    (p : Machine.Program) :
    ((Presented.interpretation G t F).tree Presented.proof).plan.run p =
      ((Presented.interpretation H s E).tree Presented.proof).plan.run p := by
  rw [CryptoLogic.Presented.Interpretation.tree_plan,
    CryptoLogic.Presented.Interpretation.tree_plan]

example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (ε : Nat → ℝ≥0∞)
    (h : BoundedByOnWithin G.prgGoal (G.challengeClass (G.reductionTime t)) F ε) :
    BoundedByOnWithin G.encryptionGoal (G.nativeClass t) F (fun n => 2 * ε n) :=
  Presented.bounded G t F ε h

-- Both entries retain the original operational witnesses for the two masks.
example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (A) (W : G.NativeWitness t F A) :
    (Presented.interpretation G t F).runWitnesses Presented.proof A (PRG.nativeWitness W) =
      [⟨(0 : Fin 1), _, PRG.maskingWitness (G.mapWitness t false F A W)⟩,
       ⟨(0 : Fin 1), _, PRG.maskingWitness (G.mapWitness t true F A W)⟩] :=
  Presented.witnesses G t F A W

-- Pullbacks can also be actual syntax rather than semantic family functions.
abbrev symbolicParameters := CryptoLogic.Presented.symbolicParameters
  (L := Logic.language) (fun _ => Unit)
abbrev symbolicFamily : CryptoLogic.Presented.FamilyExpr
    (L := Logic.language) (fun _ => Unit) Logic.Object.encryption := .atom ()
abbrev symbolicContext : CryptoLogic.Presented.Context symbolicParameters where
  length := 2
  claim := Fin.cases ⟨Logic.Object.prg, .left Logic.Binary.encryption symbolicFamily⟩
    (fun _ => ⟨Logic.Object.prg, .right Logic.Binary.encryption symbolicFamily⟩)

def symbolicProof : CryptoLogic.Presented.Derivation symbolicParameters symbolicContext
    Logic.Object.encryption symbolicFamily :=
  CryptoLogic.Presented.Derivation.binary (P := symbolicParameters) (Γ := symbolicContext)
    Logic.Binary.encryption symbolicFamily
    (Foundation.Logic.Derivation.hypothesis (T := CryptoLogic.Presented.presentation symbolicParameters)
      (Γ := symbolicContext) 0)
    (Foundation.Logic.Derivation.hypothesis (T := CryptoLogic.Presented.presentation symbolicParameters)
      (Γ := symbolicContext) 1)

example (p : Machine.Program) : CryptoLogic.Presented.Derivation.run symbolicProof p =
    [(0, ⟨Kind.masking, .masked false p⟩), (1, ⟨Kind.masking, .masked true p⟩)] := rfl

example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal) :
    (CryptoLogic.Presented.FamilyExpr.interpretation (Logic.signature G t)
      (fun X _ => match X with | .encryption => F | .prg => F)).family symbolicFamily = F := rfl

end Foundation.Symmetric.PresentedExamples

namespace CryptoOracle.CounterWholeExamples

open CryptoLogic.General Foundation.Symmetric.PRFCounter Foundation.Symmetric.PRFCounter.Resource
set_option backward.isDefEq.respectTransparency false

-- Reconstruction of the interpreted two-query proof preserves the full list
-- of resource values, stopping proofs, and distribution realizations.
example :
    let M := Logic.interpretation adaptiveScheme adaptiveTime adaptiveAllowance
    (CryptoLogic.Presented.interpretation (Logic.signature adaptiveScheme adaptiveTime adaptiveAllowance)).runWitnesses
      (CryptoLogic.Presented.quote (M.tree Logic.proof)) (fun _ => adaptiveTyped) adaptiveWitness =
    M.runWitnesses Logic.proof (fun _ => adaptiveTyped) adaptiveWitness :=
  CryptoLogic.Presented.quote_runWitnesses _ _ _

-- Both records are the exact source-to-target transformations for their side.
example :
    let M := Logic.interpretation adaptiveScheme adaptiveTime adaptiveAllowance
    let branch := fun side => (transform adaptiveScheme adaptiveTime adaptiveAllowance side).mapWitness
      (fun _ => ()) (fun _ => adaptiveTyped) adaptiveWitness
    M.runWitnesses Logic.proof (fun _ => adaptiveTyped) adaptiveWitness =
      [⟨(0 : Fin 1), _, branch false⟩, ⟨(0 : Fin 1), _, branch true⟩] :=
  Logic.witnesses adaptiveScheme adaptiveTime adaptiveAllowance _ adaptiveWitness

end CryptoOracle.CounterWholeExamples
