import Foundation.Constructions.Symmetric.PRFCounterResource
import Foundation.Crypto.Logic.Presented.Compilation
import Foundation.Crypto.Logic.Presented.Resources

/-! Compilation of the binary counter rule depends only on its presentation.
Contraction gives two occurrences of one PRF assumption. Interpreting the
same proof at a scheme and its budgets supplies both execution witnesses. -/
namespace Foundation.Symmetric.PRFCounter.Logic
open CategoryTheory CryptoLogic.General Resource
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

inductive Object where
  | encryption | prf
  deriving DecidableEq, Repr

def machine : Object → Kind
  | .encryption => .source
  | .prf => .target

inductive Binary : Object → Object → Object → Type where
  | encryption : Binary .encryption .prf .prf

abbrev language : Language system where
  Object := Object
  machine := machine
  Unary := fun _ _ => PEmpty
  unaryCompiler := fun p => nomatch p
  Binary := Binary
  binaryCompilers := fun p => match p with
    | .encryption => (.primitive (.wrap false), .primitive (.wrap true))

noncomputable def certificate (S : Scheme) (time q : Nat → Nat) :
    CertifiedBinaryReduction (sourceObject S time q)
      (targetObject S (reductionTime S time) q) (targetObject S (reductionTime S time) q) where
  left := transform S time q false
  right := transform S time q true
  leftLoss := AdvantageBound.id
  rightLoss := AdvantageBound.id
  leftNegligible := AdvantageBound.id_preservesNegligible
  rightNegligible := AdvantageBound.id_preservesNegligible
  advantage_le := by intro F A n; exact advantage_le_prf S n (A n)

noncomputable def signature (S : Scheme) (time q : Nat → Nat) : Signature language where
  interpret := fun X => match X with
    | .encryption => sourceObject S time q
    | .prf => targetObject S (reductionTime S time) q
  unary := fun p => nomatch p
  unary_compiler := fun p => nomatch p
  binary := fun p => match p with | .encryption => certificate S time q
  left_compiler := by intro X Y Z p; cases p; rfl
  right_compiler := by intro X Y Z p; cases p; rfl

abbrev parameters : CryptoLogic.Presented.Parameters language where
  Family := fun _ => Unit
  unary := fun _ _ => ()
  left := fun _ _ => ()
  right := fun _ _ => ()

abbrev twoContext : CryptoLogic.Presented.Context parameters where
  length := 2
  claim _ := ⟨Object.prf, ()⟩

abbrev context : CryptoLogic.Presented.Context parameters :=
  Foundation.Logic.Context.singleton ⟨Object.prf, ()⟩

/-- Exposing both positions permits a different bound at each leaf. -/
def twoProof : CryptoLogic.Presented.Derivation parameters twoContext Object.encryption () :=
  CryptoLogic.Presented.Derivation.binary (P := parameters) (Γ := twoContext) Binary.encryption ()
    (Foundation.Logic.Derivation.hypothesis
      (T := CryptoLogic.Presented.presentation parameters) (Γ := twoContext) 0)
    (Foundation.Logic.Derivation.hypothesis
      (T := CryptoLogic.Presented.presentation parameters) (Γ := twoContext) 1)

def reuse : Foundation.Logic.Polygraph.Forest context twoContext :=
  fun _ => Foundation.Logic.Derivation.hypothesis
    (T := CryptoLogic.Presented.presentation parameters) (Γ := context) 0

def proof : CryptoLogic.Presented.Derivation parameters context Object.encryption () :=
  twoProof.substitute reuse

theorem proof_arrow : proof.arrow =
    (show context ⟶ twoContext from Foundation.Logic.Polygraph.Cell.ofForest reuse) ≫
      twoProof.arrow := by
  rw [← Foundation.Logic.Derivation.arrow_substitute, Foundation.Logic.Polygraph.Cell.forest_ofForest]
  rfl

noncomputable def interpretation (S : Scheme) (time q : Nat → Nat) :
    CryptoLogic.Presented.Interpretation parameters (signature S time q) where
  family := fun {X} _ => match X with
    | .encryption => fun _ => ()
    | .prf => fun _ => ()
  unary := by
    intro X Y r _
    induction r with
    | identity X => rfl
    | primitive e => nomatch e
    | seq first second hf hs =>
        change _ = (second.eval (signature S time q)).reduction.mapFamily
          ((first.eval (signature S time q)).reduction.mapFamily _)
        rw [← hf, ← hs]
  left := by intro X Y Z e _; cases e; rfl
  right := by intro X Y Z e _; cases e; rfl

theorem twoRun (code : CryptoOracle.Interactive.Code) :
    CryptoLogic.Presented.Derivation.run twoProof code =
      [(0, ⟨Kind.target, CryptoOracle.CounterMasking.compile false code⟩),
       (1, ⟨Kind.target, CryptoOracle.CounterMasking.compile true code⟩)] := rfl

theorem run (code : CryptoOracle.Interactive.Code) :
    CryptoLogic.Presented.Derivation.run proof code =
      [(0, ⟨Kind.target, CryptoOracle.CounterMasking.compile false code⟩),
       (0, ⟨Kind.target, CryptoOracle.CounterMasking.compile true code⟩)] := rfl

theorem programs (code : CryptoOracle.Interactive.Code) :
    (CryptoLogic.Presented.programs parameters).map proof.arrow.op ⟨(0 : Fin 1), code⟩ =
      [⟨(0 : Fin 1), CryptoOracle.CounterMasking.compile false code⟩,
       ⟨(0 : Fin 1), CryptoOracle.CounterMasking.compile true code⟩] := rfl

/-- Extraction preserves both complete operational records, including the
query bounds, whole-program halting, and distribution realization. -/
theorem witnesses (S : Scheme) (time q : Nat → Nat) (A)
    (W : (sourceObject S time q).Witness (fun _ => ()) A) :
    (interpretation S time q).runWitnesses proof A W =
      [⟨(0 : Fin 1), _, (transform S time q false).mapWitness (fun _ => ()) A W⟩,
       ⟨(0 : Fin 1), _, (transform S time q true).mapWitness (fun _ => ()) A W⟩] := rfl

theorem runWitnesses (S : Scheme) (time q : Nat → Nat) (A)
    (W : (sourceObject S time q).Witness (fun _ => ()) A) :
    ((interpretation S time q).runWitnesses proof A W).map CertifiedOutput.emitted =
      CryptoLogic.Presented.Derivation.run proof W.code :=
  (interpretation S time q).runWitnesses_emitted proof A W

theorem twoLoss (S : Scheme) (time q : Nat → Nat) (ε : Fin 2 → Nat → ℝ≥0∞) (n : Nat) :
    ((interpretation S time q).loss twoProof).eval ε n = ε 0 n + ε 1 n := rfl

theorem loss (S : Scheme) (time q : Nat → Nat) (ε : Fin 1 → Nat → ℝ≥0∞) (n : Nat) :
    ((interpretation S time q).loss proof).eval ε n = 2 * ε 0 n := by
  change ε 0 n + ε 0 n = 2 * ε 0 n
  rw [two_mul]

/-- General soundness transports resource-restricted PRF security. -/
theorem secure (S : Scheme) (time q : Nat → Nat)
    (h : (targetObject S (reductionTime S time) q).Secure (fun _ => ())) :
    (sourceObject S time q).Secure (fun _ => ()) :=
  (interpretation S time q).sound proof (fun _ => h)

/-- The two premise occurrences may carry different concrete bounds. -/
theorem bounded_sum (S : Scheme) (time q : Nat → Nat) (ε₀ ε₁ : Nat → ℝ≥0∞)
    (h₀ : (targetObject S (reductionTime S time) q).Bounded (fun _ => ()) ε₀)
    (h₁ : (targetObject S (reductionTime S time) q).Bounded (fun _ => ()) ε₁) :
    (sourceObject S time q).Bounded (fun _ => ()) (fun n => ε₀ n + ε₁ n) := by
  let ε : Fin 2 → Nat → ℝ≥0∞ := fun i => if i.val = 0 then ε₀ else ε₁
  have hε : ∀ i, (targetObject S (reductionTime S time) q).Bounded (fun _ => ()) (ε i) := by
    intro i
    dsimp [ε]
    split <;> assumption
  exact (interpretation S time q).bounded twoProof ε hε

/-- General loss analysis gives the concrete resource-restricted bound. -/
theorem bounded (S : Scheme) (time q : Nat → Nat) (ε : Nat → ℝ≥0∞)
    (h : (targetObject S (reductionTime S time) q).Bounded (fun _ => ()) ε) :
    (sourceObject S time q).Bounded (fun _ => ()) (fun n => 2 * ε n) := by
  intro A hA n
  have hb := (interpretation S time q).bounded proof (fun _ => ε) (fun _ => h) A hA n
  change advantageProfile (sourceObject S time q).goal (fun _ => ()) A n ≤
    ((interpretation S time q).loss proof).eval (fun _ => ε) n at hb
  rw [loss] at hb
  exact hb

end Foundation.Symmetric.PRFCounter.Logic
