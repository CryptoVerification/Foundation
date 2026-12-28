module

public import Foundation.Crypto.Bounds
public import Foundation.Crypto.Compile
public import Foundation.Symmetric.PRFCounter.Resource

/-!
# Compiling the counter encryption rule

Compilation of the binary counter rule depends only on its presentation.
Contraction gives two occurrences of one PRF assumption. Interpreting the
same proof at a scheme and its budgets supplies both execution witnesses.
-/

@[expose] public section

open Crypto (Language Signature)

namespace Foundation.Symmetric.PRFCounter.Logic
open CategoryTheory CryptoLogic.General Resource
open scoped ENNReal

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

abbrev parameters := Crypto.Params.unit language

abbrev twoContext : Crypto.Context parameters :=
  .copies 2 ⟨Object.prf, ()⟩

abbrev context : Crypto.Context parameters :=
  .one ⟨Object.prf, ()⟩

/-- Exposing both positions permits a different bound at each leaf. -/
def twoProof : Crypto.Proof twoContext Object.encryption () :=
  .binary Binary.encryption (.hyp 0) (.hyp 1)

/-- Both positions use one assumption while retaining both output programs. -/
def proof : Crypto.Proof context Object.encryption () := twoProof.contract

theorem proof_arrow : proof.arrow =
    Crypto.Context.diagonal (P := parameters) ⟨Object.prf, ()⟩ 2 ≫ twoProof.arrow :=
  twoProof.contract_arrow

noncomputable def interpretation (S : Scheme) (time q : Nat → Nat) :
    Crypto.Model parameters (signature S time q) :=
  .unit (signature S time q) (fun X => match X with
      | .encryption => fun _ => ()
      | .prf => fun _ => ())
    (fun e => nomatch e)
    (by intro _ _ _ e; cases e; rfl)
    (by intro _ _ _ e; cases e; rfl)

theorem twoRun (code : CryptoOracle.Interactive.Code) :
    Crypto.Proof.run twoProof code =
      [(0, ⟨Kind.target, CryptoOracle.CounterMasking.compile false code⟩),
       (1, ⟨Kind.target, CryptoOracle.CounterMasking.compile true code⟩)] := rfl

theorem run (code : CryptoOracle.Interactive.Code) :
    Crypto.Proof.run proof code =
      [(0, ⟨Kind.target, CryptoOracle.CounterMasking.compile false code⟩),
       (0, ⟨Kind.target, CryptoOracle.CounterMasking.compile true code⟩)] := rfl

theorem programs (code : CryptoOracle.Interactive.Code) :
    (Crypto.programs parameters).map proof.arrow.op ⟨(0 : Fin 1), code⟩ =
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
      Crypto.Proof.run proof W.code :=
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
  let ε : Fin 2 → Nat → ℝ≥0∞ := Fin.cases ε₀ (fun _ => ε₁)
  exact (interpretation S time q).bounded₂ twoProof ε h₀ h₁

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
