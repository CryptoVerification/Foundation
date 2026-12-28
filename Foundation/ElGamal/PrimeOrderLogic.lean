module

public import Foundation.ElGamal.Logic
public import Foundation.ElGamal.PrimeOrderMachineSecurity

/-!
# Proof rules for prime-order ElGamal
-/

@[expose] public section

namespace ElGamal.PrimeOrderRepresentation

open CryptoLogic
open CryptoLogic.General.Backends (Kind system)

/-- The concrete executable compiler contains only the two fixed operation codes. -/
def logicCompiler : Machine.ProgramCompiler :=
  .comp (.chooseChallenge Machine.ChooseSafeValidation.program
    Machine.FramedProductSafeMultiply.program) .identity

/-- The proof is fixed before an instance family is chosen. It contains
only the public rule name and one symbolic hypothesis. -/
def logicDerivation :=
  ElGamal.Logic.derivation Machine.ChooseSafeValidation.program
    Machine.FramedProductSafeMultiply.program

theorem logicDerivation_paths :
    (Crypto.Proof.plan logicDerivation).paths =
      [((0 : Fin 1), ⟨Kind.native, .comp
        (ElGamal.Logic.reductionExpr Machine.ChooseSafeValidation.program
          Machine.FramedProductSafeMultiply.program).compiler
        (Crypto.Compiler.identity (K := system) Kind.native)⟩)] :=
  ElGamal.Logic.derivation_paths _ _

/-- Extraction produces the sole program at DDH position zero, with the
same native code used by the shared representation. -/
theorem logicDerivation_compiler (p : Machine.Program) :
    Crypto.Proof.run logicDerivation p =
      [(0, ⟨Kind.native, logicCompiler.run p⟩)] :=
  ElGamal.Logic.run Machine.ChooseSafeValidation.program
    Machine.FramedProductSafeMultiply.program p

theorem logicDerivation_compiler_run (p : Machine.Program) :
    logicCompiler.run p = chooseNormalizer.simulatorCode p := rfl

theorem logicDerivation_programs (p : Machine.Program) :
    (Crypto.programs (ElGamal.Logic.parameters Machine.ChooseSafeValidation.program
      Machine.FramedProductSafeMultiply.program)).map logicDerivation.arrow.op
        ⟨(0 : Fin 1), p⟩ = [⟨(0 : Fin 1), logicCompiler.run p⟩] :=
  ElGamal.Logic.programs_run _ _ p

/-- The concrete security theorem recovered through generic logical soundness.
The only cryptographic premise is the existing machine-class DDH assumption. -/
theorem secureINDCPA_of_secureDDH_logic
    (F : InstanceFamily (representedINDCPAGoal sampling Domain embed))
    (hDDH : SecureOnWithin (representedDDHGoal sampling Domain embed)
      (representedDDHInterface sampling Domain embed
        simulatorPrimitives.instanceCode
        (fun n x => (simulatorPrimitives.elementCode n x).triple)).pptClass
      ((representedReduction sampling Domain embed).mapFamily F)) :
    SecureOnWithin (representedINDCPAGoal sampling Domain embed)
      (representedINDCPAElementPPTClass sampling Domain embed
        simulatorPrimitives.instanceCode simulatorPrimitives.elementCode) F :=
  ElGamal.Logic.secure_of_ddh chooseNormalizer F hDDH

/-- A full native implementation certificate is produced at the same
position and for the same program as the pure proof. -/
theorem logicDerivation_witnesses
    (F : InstanceFamily (representedINDCPAGoal sampling Domain embed))
    (A : AdversaryFamily (representedINDCPAGoal sampling Domain embed) F)
    (W : (ElGamal.Logic.indCPAObject simulatorPrimitives).Witness F A) :
    (ElGamal.Logic.interpretation chooseNormalizer F).runWitnesses logicDerivation A
      (General.Backends.Native.witness W) =
    [⟨(0 : Fin 1), (representedReduction sampling Domain embed).mapAdversaryFamily F A,
      General.Backends.Native.witness
          ((ElGamal.Logic.certificate chooseNormalizer).mapWitness W)⟩] :=
  ElGamal.Logic.runWitnesses chooseNormalizer F A W

theorem logicDerivation_halts (p : BoundedProgram) (input : List Bool) :
    Machine.HaltsWithin (logicCompiler.run p.program) input
      ((ElGamal.Logic.nativeBounded chooseNormalizer p).budget input.length) :=
  ElGamal.Logic.extracted_halts chooseNormalizer p input

end ElGamal.PrimeOrderRepresentation
