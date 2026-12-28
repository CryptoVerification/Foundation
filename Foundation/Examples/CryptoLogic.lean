module

public import Foundation.Crypto.Meta.General.RegisteredPaths
public import Foundation.ElGamal.PrimeOrderLogic
public import Foundation.Examples.MachineProgramTransformation

meta import Foundation.Crypto.Meta.General.RegisteredPaths
meta import Foundation.ElGamal.PrimeOrderLogic
meta import Foundation.Examples.MachineProgramTransformation

/-!
# Compiler order and guards in a proof with cut

A proof with an unused assumption, an observable compiler order and
a guard added by cut. Executable code is computed from the diagram alone.
-/

@[expose] public section

namespace CryptoLogic.Examples

open Machine Machine.Examples
open General.Backends (Kind system nativeObject)
open CategoryTheory


inductive Object where
  | source | middle | target
  deriving DecidableEq, Repr

inductive Primitive : Object → Object → Type where
  | append : Primitive .source .middle
  | constant : Primitive .middle .target
  | guard : Primitive .target .target

abbrev language : Crypto.Language system where
  Object := Object
  machine := fun _ => .native
  Unary := Primitive
  unaryCompiler := fun e => match e with
    | .append => .primitive (.native (.suffix [.halt]))
    | .constant => .primitive (.native constantAnswerCompiler)
    | .guard => .primitive (.native .guarded)
  Binary := fun _ _ _ => PEmpty
  binaryCompilers := fun e => nomatch e

noncomputable def signature : Crypto.Signature language where
  interpret := fun _ => nativeObject (SecurityObject.ppt bitGoal bitInterface)
  unary := fun e => match e with
    | .append => General.Backends.Native.reduction (CertifiedReduction.ofTransformation
        bitInterface bitInterface (Reduction.id bitGoal) appendHaltTransformation
        AdvantageBound.id_preservesNegligible)
    | .constant => General.Backends.Native.reduction (CertifiedReduction.ofTransformation
        bitInterface bitInterface constantAnswerReduction constantAnswerTransformation
        AdvantageBound.id_preservesNegligible)
    | .guard => General.Backends.Native.reduction (CertifiedReduction.ofTransformation
        bitInterface bitInterface (Reduction.id bitGoal)
        (Reduction.MachineProgramTransformation.guarded bitInterface)
        AdvantageBound.id_preservesNegligible)
  unary_compiler := by intro _ _ e; cases e <;> rfl
  binary := fun e => nomatch e
  left_compiler := fun e => nomatch e
  right_compiler := fun e => nomatch e

abbrev parameters := Crypto.Params.unit language

noncomputable def interpretation : Crypto.Model parameters signature :=
  .unit signature (fun _ => bitFamily)
    (by intro _ _ e; cases e <;> rfl)
    (fun e => nomatch e)
    (fun e => nomatch e)

def first : Crypto.Route language .source .middle := .primitive .append
def second : Crypto.Route language .middle .target := .primitive .constant
def route := first.seq second

abbrev context : Crypto.Context parameters :=
  .two ⟨.middle, ()⟩ ⟨.target, ()⟩

def targetHypothesis : Crypto.Proof context .target () :=
  .hyp 1

def proof : Crypto.Proof context .source () :=
  .unary route targetHypothesis

theorem compile (p : Program) :
    (Crypto.programs parameters).map proof.arrow.op ⟨(0 : Fin 1), p⟩ =
      [⟨(1 : Fin 2), haltImmediately⟩] := rfl

example : ((Program.decode (Program.encode randomOutputBit)).map
    fun p => Program.encode (route.compiler.run p)) = some (Program.encode haltImmediately) := by
  rw [Program.decode_encode]
  rfl

noncomputable def sourceWitness : (signature.interpret .source).Witness bitFamily
    (bitInterface.realizeFamily bitFamily randomOutputBit (fun _ => 2)) where
  code := randomOutputBit
  resources := fun _ => 2
  executes := ⟨PolynomiallyBounded.const 2, randomOutputBit_haltsWithin_any⟩
  realizes := rfl
  admissible := randomOutputBit_ppt

theorem emitted :
    (interpretation.runWitnesses proof _ sourceWitness).map General.CertifiedOutput.emitted =
      [(1, ⟨Kind.native, haltImmediately⟩)] := by
  erw [Crypto.Model.runWitnesses_emitted]
  rfl

theorem budget (m : Nat) :
    (interpretation.runWitnesses proof _ sourceWitness).map
      (fun out => out.witness.resources m) = [1] := rfl

theorem selected_secure (h : (signature.interpret .target).Secure bitFamily) :
    (signature.interpret .source).Secure bitFamily :=
  interpretation.secure_of_single proof rfl h

example (Γ : Crypto.Context parameters) (h : Γ.length = 0) :
    ¬ Nonempty (Crypto.Proof Γ .source ()) := by
  rintro ⟨d⟩
  have i := (Crypto.Proof.plan d).first
  have hi := i.isLt
  omega

abbrev replacementContext : Crypto.Context parameters :=
  .two ⟨.target, ()⟩ ⟨.middle, ()⟩

def guardedRoute : Crypto.Route language .target .target := .primitive .guard

def guarded : Crypto.Proof replacementContext .target () :=
  .unary guardedRoute (.hyp 0)

/-- Move the selected assumption from one to zero, replacing it by a
guarded proof. The unused assumption moves to one. -/
def replacement : replacementContext ⟶ context :=
  Foundation.Logic.Polygraph.Cell.ofForest (Fin.cases
    (motive := fun i => Foundation.Logic.Derivation (Crypto.presentation parameters)
      replacementContext (context.claim i))
    (.hypothesis 1)
    (fun _ => guarded))

def cut := replacement ≫ proof.arrow

theorem cut_run (p : Program) :
    (Crypto.programs parameters).map cut.op ⟨(0 : Fin 1), p⟩ =
      [⟨(0 : Fin 2), GuardedCompiler.rawCompile haltImmediately⟩] := rfl

theorem cut_budget (m : Nat) :
    (interpretation.runWitnesses (cut.forest 0) _ sourceWitness).map
      (fun out => out.witness.resources m) =
      [GuardedCompiler.rawTraceBudget (fun _ => 1) m] := rfl

theorem cut_emitted :
    (interpretation.runWitnesses (cut.forest 0) _ sourceWitness).map
      General.CertifiedOutput.emitted =
      [(0, ⟨Kind.native, GuardedCompiler.rawCompile haltImmediately⟩)] := by
  erw [Crypto.Model.runWitnesses_emitted]
  rfl

example (h : (signature.interpret .target).Secure bitFamily) :
    (signature.interpret .source).Secure bitFamily :=
  interpretation.secure_of_single (cut.forest 0) rfl h

/-- Each output gives both a polynomial bound and termination on arbitrary
raw inputs. This holds uniformly over the position of the assumption. -/
theorem execution {Δ : Crypto.Context parameters}
    (out : General.CertifiedOutput (interpretation.context Δ)) :
    PolynomiallyBounded out.witness.resources ∧
      ∀ input, HaltsWithin out.witness.code input (out.witness.resources input.length) :=
  out.witness.executes

theorem cut_halts (input : List Bool) :
    HaltsWithin (GuardedCompiler.rawCompile haltImmediately) input
      (GuardedCompiler.rawTraceBudget (fun _ => 1) input.length) := by
  let out := (interpretation.runWitnesses (cut.forest 0) _ sourceWitness).head (by
    apply List.ne_nil_of_length_pos
    exact Nat.zero_lt_one)
  exact (execution out).2 input

#guard (ProgramCompiler.comp (.suffix [.halt]) (.constant [.halt])).run [] = [.halt]
#guard (ProgramCompiler.comp (.constant [.halt]) (.suffix [.halt])).run [] = [.halt, .halt]

def evaluate {Δ : Crypto.Context parameters} {X} (d : Crypto.Proof Δ X ())
    (p : Program) : List (Nat × Program) :=
  ((Crypto.programs parameters).map d.arrow.op ⟨(0 : Fin 1), p⟩).map
    fun x => (x.1.val, x.2)

#guard evaluate targetHypothesis randomOutputBit == [(1, randomOutputBit)]
#guard evaluate proof randomOutputBit == [(1, haltImmediately)]
#guard evaluate (cut.forest 0) randomOutputBit == [(0, GuardedCompiler.rawCompile haltImmediately)]

/-- info: true -/
#guard_msgs in
#eval ((ElGamal.Logic.reductionExpr [.halt] [.halt]).compiler.run
  ([] : Program) : Program).length == 1900

example (source : Program) :
    Crypto.Proof.run ElGamal.PrimeOrderRepresentation.logicDerivation source =
      [(0, ⟨Kind.native,
            ElGamal.PrimeOrderRepresentation.chooseNormalizer.simulatorCode source⟩)] :=
  ElGamal.PrimeOrderRepresentation.logicDerivation_compiler source

end CryptoLogic.Examples
