module

public import Foundation.CHK.PPT.Family
public import Foundation.Crypto.Bounds

import all Mathlib.Tactic.DeriveEncodable

/-!
# CHK as a two-premise rule

The executable syntax is parameterized only by a finite library of primitive programs.
The family interpretation and its cost certificates enter separately.
-/

@[expose] public section

namespace CHK.PPT

open Crypto
open CryptoLogic.General

/-- The three objects of the CHK proof language. -/
inductive Role where
  /-- The constructed IND-CCA2 game. -/
  | cca
  /-- The selective-ID encryption premise. -/
  | ibe
  /-- The strong one-time signature premise. -/
  | ots
  deriving Repr, DecidableEq

open scoped Machine.Encoding in
derive_encodable Role

/-- Machine entry points required by each game. -/
def Role.Program : Role → Type
  | .cca => Stages
  | .ibe => ExtractionCode
  | .ots => Stages

/-- Primitive compiler directions from the conclusion to its premises. -/
def Role.Edge : Role → Role → Type
  | .cca, .ibe | .cca, .ots => Unit
  | _, _ => Empty

/-- Executable code system with the two CHK compilers. -/
def system (L : Library) : CodeSystem where
  Machine := Role
  Code := Role.Program
  Primitive := Role.Edge
  machineEncodable := inferInstance
  codeEncodable := by intro m; cases m <;> simp only [Role.Program] <;> infer_instance
  primitiveEncodable := by
    intro i j
    cases i <;> cases j <;> simp only [Role.Edge] <;> infer_instance
  runPrimitive := by
    intro i j
    cases i <;> cases j <;> intro e <;> try exact Empty.elim e
    · exact compileIBE L
    · exact compileSignature L

/-- Binary inference rules with ordered premises. -/
inductive Rule : Role → Role → Role → Type where
  /-- Combine selective-ID encryption and strong one-time signatures. -/
  | chk : Rule .cca .ibe .ots

/-- Proof syntax indexed by the primitive library. -/
abbrev language (L : Library) : Language (system L) where
  Object := Role
  machine X := X
  Unary _ _ := Empty
  unaryCompiler e := nomatch e
  Binary := Rule
  binaryCompilers e := match e with
    | .chk => (.primitive (), .primitive ())

/-- The IBE hypothesis followed by the signature hypothesis. -/
abbrev assumptions (L : Library) : Context (.unit (language L)) :=
  .two ⟨.ibe, ()⟩ ⟨.ots, ()⟩

/-- This is a single reusable proof independent of the component security hypotheses. -/
def proof (L : Library) : Proof (assumptions L) .cca () := .binary .chk (.hyp 0) (.hyp 1)

/-- Both emitted programs are exactly the implementations verified above. -/
theorem run (L : Library) (p : Stages) :
    (proof L).run p =
      [(0, ⟨Role.ibe, compileIBE L p⟩), (1, ⟨Role.ots, compileSignature L p⟩)] := rfl

namespace Suite

variable (D : Suite)

/-- Reindex to the given family so the binary rule cannot be applied to unrelated schemes. -/
noncomputable def objectOf (L : Library) (r : Role) {G : CryptoGoal.{1}}
    (F : InstanceFamily G) (exec : AdversaryFamily G F → r.Program → Clock → Prop) :
    SecurityObject.{1,0} (system L) r where
  goal := G.reindex (fun _ => PUnit.{2}) (fun n _ => F n)
  execution := {
    Resources := Clock
    ExecutesWithin := fun _ p t => ∃ A, exec A p t
    Realizes := fun _ A p t => exec A p t }
  adversaries := ⟨fun _ A => (represented F exec).admissible F A⟩
  represented := by
    intro _ A h
    obtain ⟨p, t, hpt⟩ := (represented_iff exec A).mp h
    exact ⟨p, t, ⟨A, hpt⟩, hpt⟩

/-- The composed encryption family as a security object. -/
noncomputable def source := objectOf D.library .cca (G := INDCCA2) (family D.S D.I) D.SourceRuns
/-- The selective-ID security object. -/
noncomputable def reader :=
  objectOf D.library .ibe (G := selective D.S) D.I D.ExtractionRuns
/-- The strong one-time security object. -/
noncomputable def signer := objectOf D.library .ots (G := OneTime.strong) D.S D.SigningRuns

/-- Compile into the selective-ID game and transport the execution witness. -/
noncomputable def left : CertifiedTransform D.source D.reader where
  transform := {
    mapInstance := fun _ => PUnit.unit
    reduce := fun {n} _ A => toIBE (D.S n) (D.I n) A }
  compiler := .primitive ()
  mapWitness := fun _ A W =>
    let h := SourceRuns.extraction (D := D) (A := A) (P := W.code) (T := W.resources) W.realizes
    ⟨compileIBE D.library W.code, Clock.compile W.resources D.cost,
      ⟨ibeFamily D.S D.I A, h⟩, h, ⟨rfl, _, _, h⟩⟩
  code_eq := by intros; rfl

/-- Compile into the signature game and transport the execution witness. -/
noncomputable def right : CertifiedTransform D.source D.signer where
  transform := {
    mapInstance := fun _ => PUnit.unit
    reduce := fun {n} _ A => toOneTime (D.S n) (D.I n) A }
  compiler := .primitive ()
  mapWitness := fun _ A W =>
    let h := SourceRuns.signing (D := D) (A := A) (P := W.code) (T := W.resources) W.realizes
    ⟨compileSignature D.library W.code, Clock.compile W.resources D.cost,
      ⟨signatureFamily D.S D.I A, h⟩, h, ⟨rfl, _, _, h⟩⟩
  code_eq := by intros; rfl

/-- Both branches have identity loss. Their bounds are added by the binary rule. -/
noncomputable def reduction : CertifiedBinaryReduction D.source D.reader D.signer where
  left := D.left
  right := D.right
  leftLoss := AdvantageBound.id
  rightLoss := AdvantageBound.id
  leftNegligible := AdvantageBound.id_preservesNegligible
  rightNegligible := AdvantageBound.id_preservesNegligible
  advantage_le _ A n := CHK.advantage_le (D.S n) (D.I n) (A n)

/-- Interpret CHK syntax by the certified binary reduction. -/
noncomputable def signature : Signature (language D.library) where
  interpret
    | .cca => D.source
    | .ibe => D.reader
    | .ots => D.signer
  unary e := nomatch e
  unary_compiler e := nomatch e
  binary e := match e with
    | .chk => D.reduction
  left_compiler := by intro _ _ _ e; cases e; rfl
  right_compiler := by intro _ _ _ e; cases e; rfl

/-- Use the suite families at the unique index of each object. -/
noncomputable def model : Model (.unit (language D.library)) D.signature :=
  Model.unit D.signature
    (fun X => by cases X <;> exact fun _ => PUnit.unit)
    (fun e => nomatch e)
    (by intro _ _ _ e; cases e; rfl)
    (by intro _ _ _ e; cases e; rfl)

/-- Security against uniform PPT attackers, by interpreting the binary proof. -/
theorem secure (hi : SecureOnWithin (selective D.S) D.ibe D.I)
    (hs : SecureOnWithin OneTime.strong D.ots D.S) :
    SecureOnWithin INDCCA2 D.cca (family D.S D.I) :=
  D.model.sound₂ (proof D.library) hi hs

open scoped ENNReal

/-- The loss extracted from the same derivation adds the two premise bounds. -/
theorem loss (ε : Fin 2 → Nat → ℝ≥0∞) (n : Nat) :
    (D.model.loss (proof D.library)).eval ε n = ε 0 n + ε 1 n := rfl

theorem bounded {ε δ : Nat → ℝ≥0∞} (hi : BoundedByOnWithin (selective D.S) D.ibe D.I ε)
    (hs : BoundedByOnWithin OneTime.strong D.ots D.S δ) :
    BoundedByOnWithin INDCCA2 D.cca (family D.S D.I) (fun n => ε n + δ n) :=
  D.model.bounded₂ (proof D.library)
    (Fin.cases (motive := fun _ : Fin 2 => Nat → ℝ≥0∞) ε (fun _ => δ)) hi hs

/-- Every program emitted by the proof carries a matching execution certificate. -/
theorem witnesses (A : D.Attack) (W : D.source.Witness (fun _ => PUnit.unit) A) :
    (D.model.runWitnesses (proof D.library) A W).map CertifiedOutput.emitted =
      [(0, ⟨Role.ibe, compileIBE D.library W.code⟩),
       (1, ⟨Role.ots, compileSignature D.library W.code⟩)] :=
  (D.model.runWitnesses_emitted (proof D.library) A W).trans (run _ _)

end Suite
end CHK.PPT
