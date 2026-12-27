import Foundation.Constructions.Symmetric.PRGLogic
import Foundation.Crypto.Logic.Presented.Compilation
import Foundation.Crypto.Logic.Presented.Resources

/-! One fixed syntactic proof, interpreted at any generator, time bound, and
public message family. The proof and its code generator do not receive any of
those semantic arguments. Two uses of one PRG assumption stay distinct. -/
namespace Foundation.Symmetric.Generator.Presented

open CategoryTheory
open CryptoLogic.General CryptoLogic.General.Backends
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The proof parameters and context contain no generator or security game. -/
abbrev parameters : CryptoLogic.Presented.Parameters Logic.language where
  Family := fun _ => Unit
  unary := fun _ _ => ()
  left := fun _ _ => ()
  right := fun _ _ => ()

abbrev twoContext : CryptoLogic.Presented.Context parameters where
  length := 2
  claim _ := ⟨Logic.Object.prg, ()⟩

abbrev context : CryptoLogic.Presented.Context parameters where
  length := 1
  claim _ := ⟨Logic.Object.prg, ()⟩

def twoProof : CryptoLogic.Presented.Derivation parameters twoContext
    Logic.Object.encryption () :=
  CryptoLogic.Presented.Derivation.binary (P := parameters) (Γ := twoContext) Logic.Binary.encryption ()
    (Foundation.Logic.Derivation.hypothesis
      (T := CryptoLogic.Presented.presentation parameters) (Γ := twoContext) 0)
    (Foundation.Logic.Derivation.hypothesis
      (T := CryptoLogic.Presented.presentation parameters) (Γ := twoContext) 1)

/-- Contraction wires both open premises to the same hypothesis. -/
def reuse : Foundation.Logic.Polygraph.Forest context twoContext :=
  fun _ => Foundation.Logic.Derivation.hypothesis
    (T := CryptoLogic.Presented.presentation parameters) (Γ := context) 0

def proof : CryptoLogic.Presented.Derivation parameters context Logic.Object.encryption () :=
  twoProof.substitute reuse

theorem proof_arrow : proof.arrow =
    (show context ⟶ twoContext from Foundation.Logic.Polygraph.Cell.ofForest reuse) ≫
      twoProof.arrow := by
  rw [← Foundation.Logic.Derivation.arrow_substitute, Foundation.Logic.Polygraph.Cell.forest_ofForest]
  rfl

noncomputable def interpretation (G : Generator) (time : Nat → Nat)
    (F : InstanceFamily G.encryptionGoal) :
    CryptoLogic.Presented.Interpretation parameters (Logic.signature G time) where
  family := fun {X} _ => match X with
    | .encryption => F
    | .prg => F
  unary := by
    intro X Y r _
    induction r with
    | identity X => rfl
    | primitive e => nomatch e
    | seq first second hf hs =>
        change _ = (second.eval (Logic.signature G time)).reduction.mapFamily
          ((first.eval (Logic.signature G time)).reduction.mapFamily _)
        rw [← hf, ← hs]
  left := by intro X Y Z e _; cases e; rfl
  right := by intro X Y Z e _; cases e; rfl

theorem twoRun (program : Machine.Program) :
    CryptoLogic.Presented.Derivation.run twoProof program =
      [(0, ⟨Kind.masking, (reductionPrograms program).1⟩),
       (1, ⟨Kind.masking, (reductionPrograms program).2⟩)] := rfl

theorem run (program : Machine.Program) : CryptoLogic.Presented.Derivation.run proof program =
    [(0, ⟨Kind.masking, (reductionPrograms program).1⟩),
     (0, ⟨Kind.masking, (reductionPrograms program).2⟩)] := rfl

/-- The contravariant program functor keeps the order of the two outputs
and their common position, including the dependent type of each code. -/
theorem programs (program : Machine.Program) :
    (CryptoLogic.Presented.programs parameters).map proof.arrow.op ⟨(0 : Fin 1), program⟩ =
      [⟨(0 : Fin 1), (reductionPrograms program).1⟩, ⟨(0 : Fin 1), (reductionPrograms program).2⟩] := rfl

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
  let ε : Fin 2 → Nat → ℝ≥0∞ := fun i => if i.val = 0 then ε₀ else ε₁
  have hε : ∀ i : Fin 2, BoundedByOnWithin G.prgGoal
      (G.challengeClass (G.reductionTime time)) F (ε i) := by
    intro i
    dsimp [ε]
    split_ifs
    · exact h₀
    · exact h₁
  intro A hA n
  have h := (interpretation G time F).bounded twoProof ε hε A hA n
  change advantageProfile G.encryptionGoal F A n ≤ ((interpretation G time F).loss twoProof).eval ε n at h
  simpa only [twoLoss, ε, Fin.val_zero, Fin.val_one, ite_true, ite_false,
    Nat.zero_ne_one, Nat.one_ne_zero] using h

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
    ((interpretation G time F).tree twoProof).extract.map (fun leaf => (leaf.index.val, (leaf.emitted program).2)) =
      [(0, ⟨Kind.masking, .masked false program⟩),
       (1, ⟨Kind.masking, .masked true program⟩)] :=
  ((interpretation G time F).extract_emitted twoProof program).trans (twoRun program)

theorem extract_emitted (G : Generator) (time : Nat → Nat)
    (F : InstanceFamily G.encryptionGoal) (program : Machine.Program) :
    ((interpretation G time F).tree proof).extract.map (fun leaf => (leaf.index.val, (leaf.emitted program).2)) =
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
      CryptoLogic.Presented.Derivation.run proof W.program :=
  (interpretation G time F).runWitnesses_emitted proof A (PRG.nativeWitness W)

end Foundation.Symmetric.Generator.Presented
