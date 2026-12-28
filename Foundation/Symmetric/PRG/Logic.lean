module

public import Foundation.Crypto.Bounds
public import Foundation.Crypto.Compile
public import Foundation.Symmetric.PRG.Backend

/-!
# The logical rule for PRG encryption

Registration of one-time PRG encryption in the machine-independent logic.
Both premises are PRG distinguishing goals with the original public messages.
The source uses native bit code; both targets use the finite XOR controller.
The inference retains the two occurrences even when one assumption is reused.
-/

@[expose] public section

open Crypto (Language Signature)

namespace Foundation.Symmetric.Generator.Logic

open CategoryTheory CryptoLogic.General CryptoLogic.General.Backends
open scoped ENNReal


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
    runChallenge distribution (fun challenge =>
      (G.reduce (F n) side (A n) challenge).map some) := by
  unfold runChallenge
  congr 1
  funext challenge
  exact congrArg (fun p : Foundation.Probability.ProbComp (Option Bool) =>
    p.map (fun result => (⟨result, [challenge]⟩ : ChallengeOutcome
        (G.outputLength n) (Option Bool))))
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

/-! One fixed syntactic proof, interpreted at any generator, time bound, and
public message family. The proof and its code generator do not receive any of
those semantic arguments. Two uses of one PRG assumption stay distinct. -/
/-- The proof parameters and context contain no generator or security game. -/
abbrev parameters := Crypto.Params.unit language

abbrev twoContext : Crypto.Context parameters :=
  .copies 2 ⟨Object.prg, ()⟩

abbrev context : Crypto.Context parameters :=
  .one ⟨Object.prg, ()⟩

def twoProof : Crypto.Proof twoContext Object.encryption () :=
  .binary Binary.encryption (.hyp 0) (.hyp 1)

/-- Both positions use one assumption while retaining both output programs. -/
def proof : Crypto.Proof context Object.encryption () := twoProof.contract

theorem proof_arrow : proof.arrow =
    Crypto.Context.diagonal (P := parameters) ⟨Object.prg, ()⟩ 2 ≫ twoProof.arrow :=
  twoProof.contract_arrow

noncomputable def interpretation (G : Generator) (time : Nat → Nat)
    (F : InstanceFamily G.encryptionGoal) :
    Crypto.Model parameters (signature G time) :=
  .unit (signature G time) (fun X => match X with | .encryption => F | .prg => F)
    (fun e => nomatch e)
    (by intro _ _ _ e; cases e; rfl)
    (by intro _ _ _ e; cases e; rfl)

theorem twoRun (program : Machine.Program) :
    Crypto.Proof.run twoProof program =
      [(0, ⟨Kind.masking, (reductionPrograms program).1⟩),
       (1, ⟨Kind.masking, (reductionPrograms program).2⟩)] := rfl

theorem run (program : Machine.Program) : Crypto.Proof.run proof program =
    [(0, ⟨Kind.masking, (reductionPrograms program).1⟩),
     (0, ⟨Kind.masking, (reductionPrograms program).2⟩)] := rfl

/-- The contravariant program functor keeps the order of the two outputs
and their common position, including the dependent type of each code. -/
theorem programs (program : Machine.Program) :
    (Crypto.programs parameters).map proof.arrow.op ⟨(0 : Fin 1), program⟩ =
      [⟨(0 : Fin 1), (reductionPrograms program).1⟩, ⟨(0 : Fin 1),
          (reductionPrograms program).2⟩] := rfl

/-- The registered tree's loss is the sum, with no extra multiplicative
factor hidden in either branch. -/
theorem twoLoss (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (ε : Fin 2 → Nat → ℝ≥0∞) (n : Nat) :
    ((interpretation G time F).loss twoProof).eval ε n = ε 0 n + ε 1 n := rfl

/-- Concrete security is a specialization of general tree extraction,
using the same tree whose plan emits the two certified programs. -/
theorem twoBounded (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (ε₀ ε₁ : Nat → ℝ≥0∞)
    (h₀ : BoundedByOnWithin G.prgGoal (G.challengeClass (G.reductionTime time)) F ε₀)
    (h₁ : BoundedByOnWithin G.prgGoal (G.challengeClass (G.reductionTime time)) F ε₁) :
    BoundedByOnWithin G.encryptionGoal (G.nativeClass time) F (fun n => ε₀ n + ε₁ n) := by
  let ε : Fin 2 → Nat → ℝ≥0∞ := Fin.cases ε₀ (fun _ => ε₁)
  exact (interpretation G time F).bounded₂ twoProof ε h₀ h₁

theorem loss (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (ε : Fin 1 → Nat → ℝ≥0∞) (n : Nat) :
    ((interpretation G time F).loss proof).eval ε n = 2 * ε 0 n := by
  change ε 0 n + ε 0 n = 2 * ε 0 n
  exact (two_mul _).symm

theorem bounded (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (ε : Nat → ℝ≥0∞)
    (h : BoundedByOnWithin G.prgGoal (G.challengeClass (G.reductionTime time)) F ε) :
    BoundedByOnWithin G.encryptionGoal (G.nativeClass time) F (fun n => 2 * ε n) := by
  intro A hA n
  have hb := (interpretation G time F).bounded proof (fun _ => ε) (fun _ => h) A hA n
  change advantageProfile G.encryptionGoal F A n ≤
    ((interpretation G time F).loss proof).eval (fun _ => ε) n at hb
  simpa only [loss] using hb

theorem secure (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (h : SecureOnWithin G.prgGoal (G.challengeClass (G.reductionTime time)) F) :
    SecureOnWithin G.encryptionGoal (G.nativeClass time) F :=
  (interpretation G time F).sound proof (fun _ => h)

/-- Each listed output has the whole-runtime and realization certificate
provided by the general extraction theorem, for precisely the emitted code. -/
theorem twoExtract_emitted (G : Generator) (time : Nat → Nat)
    (F : InstanceFamily G.encryptionGoal) (program : Machine.Program) :
    ((interpretation G time F).tree twoProof).extract.map (fun leaf =>
      (leaf.index.val, (leaf.emitted program).2)) =
      [(0, ⟨Kind.masking, .masked false program⟩),
       (1, ⟨Kind.masking, .masked true program⟩)] :=
  ((interpretation G time F).extract_emitted twoProof program).trans (twoRun program)

theorem extract_emitted (G : Generator) (time : Nat → Nat)
    (F : InstanceFamily G.encryptionGoal) (program : Machine.Program) :
    ((interpretation G time F).tree proof).extract.map (fun leaf =>
      (leaf.index.val, (leaf.emitted program).2)) =
      [(0, ⟨Kind.masking, .masked false program⟩),
       (0, ⟨Kind.masking, .masked true program⟩)] :=
  ((interpretation G time F).extract_emitted proof program).trans (run program)

/-- Both records carry exactly the operational witnesses obtained by
the masking simulation, including their stopping and realization proofs. -/
theorem witnesses (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (A) (W : G.NativeWitness time F A) :
    (interpretation G time F).runWitnesses proof A (PRG.nativeWitness W) =
      [⟨(0 : Fin 1), _, PRG.maskingWitness (G.mapWitness time false F A W)⟩,
       ⟨(0 : Fin 1), _, PRG.maskingWitness (G.mapWitness time true F A W)⟩] := rfl

theorem twoWitnesses (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (A) (W : G.NativeWitness time F A) :
    (interpretation G time F).runWitnesses twoProof A (PRG.nativeWitness W) =
      [⟨(0 : Fin 2), _, PRG.maskingWitness (G.mapWitness time false F A W)⟩,
       ⟨(1 : Fin 2), _, PRG.maskingWitness (G.mapWitness time true F A W)⟩] := rfl

theorem runWitnesses (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (A) (W : G.NativeWitness time F A) :
    ((interpretation G time F).runWitnesses proof A (PRG.nativeWitness W)).map
        CertifiedOutput.emitted =
      Crypto.Proof.run proof W.program :=
  (interpretation G time F).runWitnesses_emitted proof A (PRG.nativeWitness W)

end Foundation.Symmetric.Generator.Logic
