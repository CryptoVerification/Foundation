import Foundation.Crypto.Logic.General.Backends
import Foundation.Crypto.Logic.General.Syntax

/-! Registration of one-time PRG encryption in the machine-independent logic.
Both premises are PRG distinguishing goals with the original public messages.
The source uses native bit code; both targets use the finite XOR controller.
The inference retains the two occurrences even when one assumption is reused. -/
namespace Foundation.Symmetric.Generator.Logic

open CryptoLogic.General CryptoLogic.General.Backends

set_option backward.isDefEq.respectTransparency false

inductive Object where
  | encryption | prg
  deriving DecidableEq, Repr

def machine : Object → Kind
  | .encryption => .native
  | .prg => .masking

inductive Binary : Object → Object → Object → Type where
  | encryption : Binary .encryption .prg .prg

abbrev language : Language system where
  Object := Object
  machine := machine
  Unary := fun _ _ => PEmpty
  unaryCompiler := fun e => nomatch e
  Binary := Binary
  binaryCompilers := fun e => match e with
    | .encryption => (.primitive (.mask false), .primitive (.mask true))

/-- The registered binary inference uses the operationally certified
compilers and the previously proved sum of the two PRG advantages. -/
noncomputable def certificate (G : Generator) (time : Nat → Nat) :
    CertifiedBinaryReduction (prgNativeObject G time)
      (prgMaskingObject G (G.reductionTime time))
      (prgMaskingObject G (G.reductionTime time)) where
  left := PRG.transform G time false
  right := PRG.transform G time true
  leftLoss := AdvantageBound.id
  rightLoss := AdvantageBound.id
  leftNegligible := AdvantageBound.id_preservesNegligible
  rightNegligible := AdvantageBound.id_preservesNegligible
  advantage_le := by intro F A n; exact G.advantage_le n (F n) (A n)

noncomputable def signature (G : Generator) (time : Nat → Nat) : Signature language where
  interpret := fun X => match X with
    | .encryption => prgNativeObject G time
    | .prg => prgMaskingObject G (G.reductionTime time)
  unary := fun e => nomatch e
  unary_compiler := fun e => nomatch e
  binary := fun e => match e with | .encryption => certificate G time
  left_compiler := by intro X Y Z e; cases e; rfl
  right_compiler := by intro X Y Z e; cases e; rfl

/-- The actual emitted masking code halts at the certified whole-runtime
bound, for every length-correct challenge and every native coin branch. -/
theorem emitted_halts (G : Generator) (time : Nat → Nat) (side : Bool)
    (F : InstanceFamily G.encryptionGoal) (A : AdversaryFamily G.encryptionGoal F)
    (W : G.NativeWitness time F A) (n : Nat) (challenge : Bits (G.outputLength n)) :
    Machine.Masking.HaltsWithin (Machine.Masking.compile side W.program)
      (Machine.Masking.initial (Machine.Masking.compile side W.program)
        (G.header n (F n)) (F n).1.toList (F n).2.toList challenge.toList)
      (G.reductionTime time n) := by
  cases side with
  | false => exact (certificate G time).left.compiler_executes F A (PRG.nativeWitness W) n challenge
  | true => exact (certificate G time).right.compiler_executes F A (PRG.nativeWitness W) n challenge

/-- The emitted code realizes each semantic branch on every challenge.
This is the general execution interface's exact distribution equality. -/
theorem emitted_output (G : Generator) (time : Nat → Nat) (side : Bool)
    (F : InstanceFamily G.encryptionGoal) (A : AdversaryFamily G.encryptionGoal F)
    (W : G.NativeWitness time F A) (n : Nat) (challenge : Bits (G.outputLength n)) :
    Machine.Masking.output (Machine.Masking.compile side W.program)
      (Machine.Masking.initial (Machine.Masking.compile side W.program)
        (G.header n (F n)) (F n).1.toList (F n).2.toList challenge.toList)
      (G.reductionTime time n) = (G.reduce (F n) side (A n) challenge).map some := by
  cases side with
  | false => exact (certificate G time).left.compiler_realizes F A (PRG.nativeWitness W) n challenge
  | true => exact (certificate G time).right.compiler_realizes F A (PRG.nativeWitness W) n challenge

/-- Full result-and-trace equality for any challenge distribution, obtained
from the general certified compiler's pointwise realization theorem. -/
theorem emitted_realizes (G : Generator) (time : Nat → Nat) (side : Bool)
    (F : InstanceFamily G.encryptionGoal) (A : AdversaryFamily G.encryptionGoal F)
    (W : G.NativeWitness time F A) (n : Nat)
    (distribution : Foundation.Probability.ProbComp (Bits (G.outputLength n))) :
    runChallenge distribution (fun challenge =>
      Machine.Masking.output (Machine.Masking.compile side W.program)
        (Machine.Masking.initial (Machine.Masking.compile side W.program) (G.header n (F n))
          (F n).1.toList (F n).2.toList challenge.toList) (G.reductionTime time n)) =
    runChallenge distribution (fun challenge => (G.reduce (F n) side (A n) challenge).map some) := by
  unfold runChallenge
  congr 1
  funext challenge
  exact congrArg (fun p : Foundation.Probability.ProbComp (Option Bool) =>
    p.map (fun result => (⟨result, [challenge]⟩ : ChallengeOutcome (G.outputLength n) (Option Bool))))
    (emitted_output G time side F A W n challenge)

/-- One challenge acquisition per branch is a property of every outcome
in the complete experiment, which also records the challenge itself. -/
theorem emitted_queries (G : Generator) (time : Nat → Nat) (side : Bool)
    (F : InstanceFamily G.encryptionGoal) (A : AdversaryFamily G.encryptionGoal F)
    (W : G.NativeWitness time F A) (n : Nat)
    (distribution : Foundation.Probability.ProbComp (Bits (G.outputLength n)))
    (outcome : ChallengeOutcome (G.outputLength n) (Option Bool))
    (h : outcome ∈ (runChallenge distribution (fun challenge =>
      Machine.Masking.output (Machine.Masking.compile side W.program)
        (Machine.Masking.initial (Machine.Masking.compile side W.program) (G.header n (F n))
          (F n).1.toList (F n).2.toList challenge.toList) (G.reductionTime time n))).support) :
    outcome.trace.length = 1 := runChallenge_queries _ _ outcome h

end Foundation.Symmetric.Generator.Logic
