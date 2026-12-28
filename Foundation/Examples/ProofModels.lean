module

public import Foundation.Examples.CounterWhole
public import Foundation.Examples.PRGLogic
public import Foundation.Examples.PureLogic
public import Foundation.Symmetric.PRG.Logic

meta import Foundation.Examples.CounterWhole
meta import Foundation.Examples.PRGLogic
meta import Foundation.Examples.PureLogic
meta import Foundation.Symmetric.PRG.Logic

/-!
# Executable syntax across proof models

Executable syntax without a security interpretation, repeated assumptions,
multiple models, and preservation of whole interactive execution certificates.
-/

@[expose] public section

namespace Foundation.Symmetric.ProofModels

open CryptoLogic.General CryptoLogic.General.Backends
open Generator
open scoped ENNReal

-- No generator, time bound, message family, or semantic signature is passed.
/-- info: true -/
#guard_msgs in
#eval LogicExamples.programs (Crypto.Proof.run
  Logic.proof Examples.testProgram) ==
  [(0, .masked false Examples.testProgram), (0, .masked true Examples.testProgram)]

-- The same proof admits two independently chosen interpretations. Both keep
-- the exact emitted code, even when their execution bounds differ.
example (G H : Generator) (t s : Nat → Nat)
    (F : InstanceFamily G.encryptionGoal) (E : InstanceFamily H.encryptionGoal)
    (p : Machine.Program) :
    ((Logic.interpretation G t F).tree Logic.proof).plan.run p =
      ((Logic.interpretation H s E).tree Logic.proof).plan.run p := by
  rw [Crypto.Model.tree_plan,
    Crypto.Model.tree_plan]
  rfl

example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (ε : Nat → ℝ≥0∞)
    (h : BoundedByOnWithin G.prgGoal (G.challengeClass (G.reductionTime t)) F ε) :
    BoundedByOnWithin G.encryptionGoal (G.nativeClass t) F (fun n => 2 * ε n) :=
  Logic.bounded G t F ε h

-- Both entries retain the original operational witnesses for the two masks.
example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (A) (W : G.NativeWitness t F A) :
    (Logic.interpretation G t F).runWitnesses Logic.proof A (PRG.nativeWitness W) =
      [⟨(0 : Fin 1), _, PRG.maskingWitness (G.mapWitness t false F A W)⟩,
       ⟨(0 : Fin 1), _, PRG.maskingWitness (G.mapWitness t true F A W)⟩] :=
  Logic.witnesses G t F A W

-- Pullbacks can also be actual syntax rather than semantic family functions.
abbrev symbolicParameters := Crypto.Params.symbolic
  (L := Logic.language) (fun _ => Unit)
abbrev symbolicFamily : Crypto.FamilyExpr
    (L := Logic.language) (fun _ => Unit) Logic.Object.encryption := .atom ()
abbrev symbolicContext : Crypto.Context symbolicParameters :=
  .two ⟨Logic.Object.prg, .left Logic.Binary.encryption symbolicFamily⟩ ⟨Logic.Object.prg,
    .right Logic.Binary.encryption symbolicFamily⟩

def symbolicProof : Crypto.Proof symbolicContext
    Logic.Object.encryption symbolicFamily :=
  .binary Logic.Binary.encryption (.hyp 0) (.hyp 1)

example (p : Machine.Program) : Crypto.Proof.run symbolicProof p =
    [(0, ⟨Kind.masking, .masked false p⟩), (1, ⟨Kind.masking, .masked true p⟩)] := rfl

example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal) :
    (Crypto.Model.symbolic (Logic.signature G t)
      (fun X _ => match X with | .encryption => F | .prg => F)).family symbolicFamily = F := rfl

end Foundation.Symmetric.ProofModels

namespace CryptoOracle.CounterWholeExamples

open CryptoLogic.General Foundation.Symmetric.PRFCounter Foundation.Symmetric.PRFCounter.Resource

-- Reconstruction of the interpreted two-query proof preserves the full list
-- of resource values, stopping proofs, and distribution realizations.
example :
    let M := Logic.interpretation adaptiveScheme adaptiveTime adaptiveAllowance
    (Crypto.Model.ofSignature (Logic.signature adaptiveScheme adaptiveTime
        adaptiveAllowance)).runWitnesses
      (Crypto.quote (M.tree Logic.proof)) (fun _ => adaptiveTyped) adaptiveWitness =
    M.runWitnesses Logic.proof (fun _ => adaptiveTyped) adaptiveWitness :=
  Crypto.quote_runWitnesses _ _ _

-- Both records are the exact source-to-target transformations for their side.
example :
    let M := Logic.interpretation adaptiveScheme adaptiveTime adaptiveAllowance
    let branch := fun side =>
      (transform adaptiveScheme adaptiveTime adaptiveAllowance side).mapWitness
      (fun _ => ()) (fun _ => adaptiveTyped) adaptiveWitness
    M.runWitnesses Logic.proof (fun _ => adaptiveTyped) adaptiveWitness =
      [⟨(0 : Fin 1), _, branch false⟩, ⟨(0 : Fin 1), _, branch true⟩] :=
  Logic.witnesses adaptiveScheme adaptiveTime adaptiveAllowance _ adaptiveWitness

end CryptoOracle.CounterWholeExamples
