import Foundation.Crypto.Meta.General.RegisteredPaths
import Foundation.Examples.MachineProgramTransformation
import Foundation.Constructions.ElGamal.PrimeOrderLogic

/-! A proof with an unused assumption, an observable compiler order and
a guard added by cut. Executable code is computed from the diagram alone. -/
namespace CryptoLogic.Examples

open Machine Machine.Examples
open General.Backends (Kind system nativeObject)
open CategoryTheory

set_option backward.isDefEq.respectTransparency false

inductive Object where
  | source | middle | target
  deriving DecidableEq, Repr

inductive Primitive : Object → Object → Type where
  | append : Primitive .source .middle
  | constant : Primitive .middle .target
  | guard : Primitive .target .target

abbrev language : General.Language system where
  Object := Object
  machine := fun _ => .native
  Unary := Primitive
  unaryCompiler := fun e => match e with
    | .append => .primitive (.native (.suffix [.halt]))
    | .constant => .primitive (.native constantAnswerCompiler)
    | .guard => .primitive (.native .guarded)
  Binary := fun _ _ _ => PEmpty
  binaryCompilers := fun e => nomatch e

noncomputable def signature : General.Signature language where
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

abbrev parameters : Presented.Parameters language where
  Family := fun _ => Unit
  unary := fun _ _ => ()
  left := fun e => nomatch e
  right := fun e => nomatch e

noncomputable def interpretation : Presented.Interpretation parameters signature where
  family := fun _ => bitFamily
  unary := by
    intro X Y r _
    induction r with
    | identity => rfl
    | primitive e => cases e <;> rfl
    | seq r s hr hs =>
      change _ = (s.eval signature).reduction.mapFamily ((r.eval signature).reduction.mapFamily _)
      rw [← hr (), ← hs ()]
  left := fun e => nomatch e
  right := fun e => nomatch e

def first : General.ReductionExpr language .source .middle := .primitive .append
def second : General.ReductionExpr language .middle .target := .primitive .constant
def route := first.seq second

abbrev context : Presented.Context parameters where
  length := 2
  claim := Fin.cases ⟨.middle, ()⟩ (fun _ => ⟨.target, ()⟩)

def targetHypothesis : Presented.Derivation parameters context .target () :=
  Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := context) 1

def proof : Presented.Derivation parameters context .source () :=
  Presented.Derivation.transport (P := parameters) (Γ := context) route () targetHypothesis

theorem compile (p : Program) :
    (Presented.programs parameters).map proof.arrow.op ⟨(0 : Fin 1), p⟩ =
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
  rw [Presented.Interpretation.runWitnesses_emitted]
  rfl

theorem budget (m : Nat) :
    (interpretation.runWitnesses proof _ sourceWitness).map
      (fun out => out.witness.resources m) = [1] := rfl

theorem selected_secure (h : (signature.interpret .target).Secure bitFamily) :
    (signature.interpret .source).Secure bitFamily :=
  interpretation.secure_of_single proof rfl h

example (Γ : Presented.Context parameters) (h : Γ.length = 0) :
    ¬ Nonempty (Presented.Derivation parameters Γ .source ()) := by
  rintro ⟨d⟩
  have i := (Presented.Derivation.plan d).first
  have hi := i.isLt
  omega

abbrev replacementContext : Presented.Context parameters where
  length := 2
  claim := Fin.cases ⟨.target, ()⟩ (fun _ => ⟨.middle, ()⟩)

def guardedRoute : General.ReductionExpr language .target .target := .primitive .guard

def guarded : Presented.Derivation parameters replacementContext .target () :=
  Presented.Derivation.transport (P := parameters) (Γ := replacementContext) guardedRoute ()
    (Foundation.Logic.Derivation.hypothesis
      (T := Presented.presentation parameters) (Γ := replacementContext) 0)

/-- Move the selected assumption from one to zero, replacing it by a
guarded proof. The unused assumption moves to one. -/
def replacement : replacementContext ⟶ context :=
  Foundation.Logic.Polygraph.Cell.ofForest (Fin.cases
    (motive := fun i => Foundation.Logic.Derivation (Presented.presentation parameters)
      replacementContext (context.claim i))
    (Foundation.Logic.Derivation.hypothesis
      (T := Presented.presentation parameters) (Γ := replacementContext) 1)
    (fun _ => guarded))

def cut := replacement ≫ proof.arrow

theorem cut_run (p : Program) :
    (Presented.programs parameters).map cut.op ⟨(0 : Fin 1), p⟩ =
      [⟨(0 : Fin 2), GuardedCompiler.rawCompile haltImmediately⟩] := rfl

theorem cut_budget (m : Nat) :
    (interpretation.runWitnesses (cut.forest 0) _ sourceWitness).map
      (fun out => out.witness.resources m) =
      [GuardedCompiler.rawTraceBudget (fun _ => 1) m] := rfl

theorem cut_emitted :
    (interpretation.runWitnesses (cut.forest 0) _ sourceWitness).map General.CertifiedOutput.emitted =
      [(0, ⟨Kind.native, GuardedCompiler.rawCompile haltImmediately⟩)] := by
  rw [Presented.Interpretation.runWitnesses_emitted]
  rfl

example (h : (signature.interpret .target).Secure bitFamily) :
    (signature.interpret .source).Secure bitFamily :=
  interpretation.secure_of_single (cut.forest 0) rfl h

/-- Each output gives both a polynomial bound and termination on arbitrary
raw inputs. This holds uniformly over the position of the assumption. -/
theorem execution {Δ : Presented.Context parameters}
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

def evaluate {Δ : Presented.Context parameters} {X} (d : Presented.Derivation parameters Δ X ())
    (p : Program) : List (Nat × Program) :=
  ((Presented.programs parameters).map d.arrow.op ⟨(0 : Fin 1), p⟩).map
    fun x => (x.1.val, x.2)

#guard evaluate targetHypothesis randomOutputBit == [(1, randomOutputBit)]
#guard evaluate proof randomOutputBit == [(1, haltImmediately)]
#guard evaluate (cut.forest 0) randomOutputBit == [(0, GuardedCompiler.rawCompile haltImmediately)]

/-- info: true -/
#guard_msgs in
#eval ((ElGamal.Logic.reductionExpr [.halt] [.halt]).compiler.run ([] : Program) : Program).length == 1900

example (source : Program) :
    Presented.Derivation.run ElGamal.PrimeOrderRepresentation.logicDerivation source =
      [(0, ⟨Kind.native, ElGamal.PrimeOrderRepresentation.chooseNormalizer.simulatorCode source⟩)] :=
  ElGamal.PrimeOrderRepresentation.logicDerivation_compiler source

end CryptoLogic.Examples
