import Foundation.Constructions.ElGamal.MachineSecurity
import Foundation.Crypto.Logic.General.Backends
import Foundation.Crypto.Logic.Presented.Compilation
import Foundation.Crypto.Logic.Presented.Resources

/-! A native ElGamal rule in the categorical presentation. Its single
symbolic hypothesis is the image of the source family under the registered
reduction. Only the interpretation receives a concrete instance family or
machine certificates. -/

namespace ElGamal.Logic

open CryptoLogic Machine
open CryptoLogic.General.Backends (Kind system nativeObject)
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

variable
  {sampling : (n : Nat) → (params : DDHParameters) → Option (DDHFiniteSampling params)}
  {X : Nat → Type 1} {embed : ∀ n, X n → ConcreteInstance sampling n}

noncomputable def indCPAObject (M : RepresentedSimulatorPrimitives sampling X embed) :
    SecurityObject where
  goal := representedINDCPAGoal sampling X embed
  interface := representedINDCPAElementInterface sampling X embed M.instanceCode M.elementCode
  adversaries := representedINDCPAElementPPTClass sampling X embed M.instanceCode M.elementCode
  represented := by
    intro F A h
    obtain ⟨p, q, _size, hq, hHalts, _hSize, _hChoose, _hGuess, hRealizes⟩ := h
    exact ⟨⟨p, q, hq, hHalts⟩, hRealizes⟩

noncomputable def ddhObject (M : RepresentedSimulatorPrimitives sampling X embed) :
    SecurityObject :=
  SecurityObject.ppt (representedDDHGoal sampling X embed)
    (representedDDHInterface sampling X embed M.instanceCode
      (fun n x => (M.elementCode n x).triple))

/-- The analysis witness is independent of the instance family. It bounds all
finite inputs, including malformed requests, for exactly the native output code. -/
noncomputable def nativeBounded {M : RepresentedSimulatorPrimitives sampling X embed}
    (N : RepresentedChooseNormalizer M) (p : BoundedProgram) : BoundedProgram where
  program := N.simulatorCode p.program
  budget := Classical.choose (N.nativeSimulator_polynomialTime
    p.program p.budget p.polynomial p.halts)
  polynomial := (Classical.choose_spec (N.nativeSimulator_polynomialTime
    p.program p.budget p.polynomial p.halts)).1
  halts := (Classical.choose_spec (N.nativeSimulator_polynomialTime
    p.program p.budget p.polynomial p.halts)).2

/-- A primitive with real code, all-input polynomial runtime, exact adversary
realization, reachable-class preservation, and identity advantage loss. -/
noncomputable def certificate {M : RepresentedSimulatorPrimitives sampling X embed}
    (N : RepresentedChooseNormalizer M) : CertifiedReduction (indCPAObject M) (ddhObject M) where
  reduction := representedReduction sampling X embed
  compiler := N.simulatorCompiler
  budget := fun p => (nativeBounded N p).budget
  polynomial := fun p => (nativeBounded N p).polynomial
  halts := fun p => (nativeBounded N p).halts
  realizes := by
    intro F A p h
    exact N.nativeSimulator_realizes F A p.program p.budget (nativeBounded N p).budget
      p.halts h (fun n x first second last => (nativeBounded N p).halts _)
  admissibility := N.nativeSimulator_preservesAdmissibility
  negligible := AdvantageBound.id_preservesNegligible

inductive Object where
  | indCPA
  | ddh
  deriving DecidableEq, Repr

inductive Primitive : Object → Object → Type where
  | elGamalToDDH : Primitive .indCPA .ddh

/-- Both payloads are finite native programs. -/
abbrev language (normalizer multiply : Program) : General.Language system where
  Object := Object
  machine _ := Kind.native
  Unary := Primitive
  unaryCompiler := fun e => match e with
    | .elGamalToDDH =>
      .primitive (General.Backends.Primitive.native (.chooseChallenge normalizer multiply))
  Binary := fun _ _ _ => PEmpty
  binaryCompilers := fun e => nomatch e

/-- There is one family variable. Its DDH image is a formal application
of the rule, so a proof cannot supply an unrelated assumption. -/
inductive Seed : Object → Type where
  | instances : Seed .indCPA

section Syntax

variable (normalizer multiply : Program)

def reductionExpr : General.ReductionExpr (language normalizer multiply) .indCPA .ddh :=
  .primitive Primitive.elGamalToDDH

abbrev parameters := Presented.symbolicParameters (L := language normalizer multiply) Seed

def instances : (parameters normalizer multiply).Family Object.indCPA :=
  .atom Seed.instances

abbrev context : Presented.Context (parameters normalizer multiply) where
  length := 1
  claim _ := ⟨Object.ddh, .unary (reductionExpr normalizer multiply) (instances normalizer multiply)⟩

def derivation : Presented.Derivation (parameters normalizer multiply)
    (context normalizer multiply) Object.indCPA (instances normalizer multiply) :=
  Presented.Derivation.transport (P := parameters normalizer multiply)
    (Γ := context normalizer multiply) (reductionExpr normalizer multiply)
    (instances normalizer multiply) (Foundation.Logic.Derivation.hypothesis
      (T := Presented.presentation (parameters normalizer multiply))
      (Γ := context normalizer multiply) 0)

/-- Exact path in the typed compiler language, including the concluding
identity at the single DDH premise. -/
theorem derivation_paths :
    (Presented.Derivation.plan (derivation normalizer multiply)).paths =
      [((0 : Fin 1), ⟨Kind.native,
        .comp (reductionExpr normalizer multiply).compiler
          (General.Compiler.identity (K := system) Kind.native)⟩)] := rfl

theorem derivation_selected :
    (Presented.Derivation.plan (derivation normalizer multiply)).first.val = 0 := rfl

/-- The context morphism acts on code contravariantly. Its sole output is
the newly compiled program at the typed position of the DDH assumption. -/
theorem programs_run (p : Program) :
    (Presented.programs (parameters normalizer multiply)).map
      (derivation normalizer multiply).arrow.op ⟨(0 : Fin 1), p⟩ =
      [⟨(0 : Fin 1), (ProgramCompiler.chooseChallenge normalizer multiply).run p⟩] := rfl

theorem run (p : Program) :
    Presented.Derivation.run (derivation normalizer multiply) p =
      [(0, ⟨Kind.native, (ProgramCompiler.chooseChallenge normalizer multiply).run p⟩)] := rfl

end Syntax

/- Exercise the proof evaluator on small payloads and check the selected
premise as well as the machine tag. -/
#guard match Presented.Derivation.run (derivation [.halt] [.halt]) ([] : Program) with
  | [(0, ⟨Kind.native, code⟩)] => (code : Program).length == 1900
  | _ => false

variable {M : RepresentedSimulatorPrimitives sampling X embed}
  (N : RepresentedChooseNormalizer M)
  (F : InstanceFamily (representedINDCPAGoal sampling X embed))

/-- Register the proof of the native all-input bound and exact realization
at the rule whose code occurs in the presentation. -/
noncomputable def signature : General.Signature (language N.program M.multiplyProgram) where
  interpret := fun o => match o with
    | .indCPA => nativeObject (indCPAObject M)
    | .ddh => nativeObject (ddhObject M)
  unary := fun e => match e with
    | .elGamalToDDH => General.Backends.Native.reduction (certificate N)
  unary_compiler := by intro _ _ e; cases e; rfl
  binary := fun e => nomatch e
  left_compiler := fun e => nomatch e
  right_compiler := fun e => nomatch e

noncomputable def interpretation :
    Presented.Interpretation (parameters N.program M.multiplyProgram) (signature N) :=
  Presented.FamilyExpr.interpretation (signature N) (Seed := Seed)
    (fun _ seed => match seed with | .instances => F)

theorem interpreted_premise :
    ((interpretation N F).context (context N.program M.multiplyProgram)).claim (0 : Fin 1) =
      ⟨Object.ddh, (representedReduction sampling X embed).mapFamily F⟩ := rfl

theorem derivation_compiler_run (p : Program) :
    Presented.Derivation.run (derivation N.program M.multiplyProgram) p =
      [(0, ⟨Kind.native, N.simulatorCode p⟩)] :=
  run N.program M.multiplyProgram p

/-- Equality of the full dependent certificate, including the observer's
code, budget, all-input stopping proof, realization and admissibility. -/
theorem runWitnesses (A : AdversaryFamily (representedINDCPAGoal sampling X embed) F)
    (W : (indCPAObject M).Witness F A) :
    (interpretation N F).runWitnesses (derivation N.program M.multiplyProgram) A
      (General.Backends.Native.witness W) =
    [⟨(0 : Fin 1), (representedReduction sampling X embed).mapAdversaryFamily F A,
      General.Backends.Native.witness ((certificate N).mapWitness W)⟩] := rfl

theorem emitted (A : AdversaryFamily (representedINDCPAGoal sampling X embed) F)
    (W : (indCPAObject M).Witness F A) :
    ((interpretation N F).runWitnesses (derivation N.program M.multiplyProgram) A
      (General.Backends.Native.witness W)).map General.CertifiedOutput.emitted =
      [(0, ⟨Kind.native, N.simulatorCode W.bounded.program⟩)] :=
  ((interpretation N F).runWitnesses_emitted (derivation N.program M.multiplyProgram)
    A (General.Backends.Native.witness W)).trans
    (derivation_compiler_run N W.bounded.program)

/-- No extra loss is introduced by the inference or its interpretation. -/
theorem loss (ε : Fin 1 → Nat → ℝ≥0∞) (n : Nat) :
    ((interpretation N F).loss (derivation N.program M.multiplyProgram)).eval ε n = ε 0 n := rfl

include N in
theorem bounded_of_ddh (ε : Nat → ℝ≥0∞)
    (hDDH : BoundedByOnWithin (ddhObject M).goal (ddhObject M).adversaries
      ((representedReduction sampling X embed).mapFamily F) ε) :
    BoundedByOnWithin (indCPAObject M).goal (indCPAObject M).adversaries F ε :=
  (interpretation N F).bounded (derivation N.program M.multiplyProgram)
    (fun _ => ε) (fun _ => hDDH)

include N in
theorem secure_of_ddh
    (hDDH : (ddhObject M).Secure ((representedReduction sampling X embed).mapFamily F)) :
    (indCPAObject M).Secure F :=
  (interpretation N F).sound (derivation N.program M.multiplyProgram) (fun _ => hDDH)

/-- Even a source program without a security witness gets an all-input
polynomial bound on the precise code generated by this proof. -/
theorem extracted_program (p : BoundedProgram) :
    Presented.Derivation.run (derivation N.program M.multiplyProgram) p.program =
      [(0, ⟨Kind.native, (nativeBounded N p).program⟩)] ∧
    PolynomiallyBounded (nativeBounded N p).budget ∧
    ∀ input, HaltsWithin (nativeBounded N p).program input
      ((nativeBounded N p).budget input.length) :=
  ⟨derivation_compiler_run N p.program, (certificate N).polynomial p, (certificate N).halts p⟩

theorem extracted_halts (p : BoundedProgram) (input : List Bool) :
    HaltsWithin (N.simulatorCode p.program) input ((nativeBounded N p).budget input.length) :=
  (extracted_program N p).2.2 input

end ElGamal.Logic
