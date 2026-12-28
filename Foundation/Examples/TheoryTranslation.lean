module

public import Foundation.Crypto.Composite
public import Foundation.Examples.CryptoLogic
public import Foundation.Examples.PureLogic

meta import Foundation.Crypto.Composite
meta import Foundation.Examples.CryptoLogic
meta import Foundation.Examples.PureLogic

/-!
# Checking a translation by derived-rule expansion

Derived-rule expansion checked with observable compiler order and actual
native execution witnesses. The first compiler appends a halt; the second
replaces the whole code by a constant-answer program.
-/

@[expose] public section

namespace Foundation.Logic.TranslationExamples

open Foundation.Logic.Examples

example : (Translation.identity theory).translate proof = proof :=
  Translation.translate_identity proof
example : ((Translation.identity theory).comp (Translation.identity theory)).translate proof =
    proof := rfl
example : (Translation.identity theory).translate (proof.substitute (fun _ => closed)) =
    ((Translation.identity theory).translate proof).substitute
      (fun _ => (Translation.identity theory).translate closed) :=
  Translation.translate_substitute _ _ _
example : ((Translation.identity theory).translate proof).eval numeric (fun _ => 2) =
    proof.eval ((Translation.identity theory).pullback numeric) (fun _ => 2) :=
  Translation.eval_translate _ _ _ _

end Foundation.Logic.TranslationExamples

namespace Crypto.CompositeExamples
open CryptoLogic

open General General.Backends Machine Machine.Examples
open scoped ENNReal

open CryptoLogic.Examples (first second)

abbrev context : Foundation.Logic.Context (CompositeRule.presentation Examples.parameters) where
  length := 2
  claim := Fin.cases ⟨Examples.Object.middle, ()⟩ (fun _ => ⟨Examples.Object.target, ()⟩)

def proof : Foundation.Logic.Derivation (CompositeRule.presentation Examples.parameters) context
    ⟨Examples.Object.source, ()⟩ :=
  Foundation.Logic.Derivation.apply (T := CompositeRule.presentation Examples.parameters)
    (CompositeRule.Rule.seq first second ())
    (fun _ => Foundation.Logic.Derivation.hypothesis (T :=
        CompositeRule.presentation Examples.parameters)
      (Γ := context) 1)

def expanded := (CompositeRule.expansion (P := Examples.parameters)).translate proof

/-- info: true -/
#guard_msgs in
#eval (Crypto.Proof.run expanded randomOutputBit).map
  (fun (i, code) => match code with
    | ⟨.native, p⟩ => (i, Program.encode p == Program.encode haltImmediately)
    | _ => (i, false)) == [(1, true)]

-- Reversing the order would append an extra instruction.
example : first.compiler.run (second.compiler.run randomOutputBit) ≠
    second.compiler.run (first.compiler.run randomOutputBit) := by
  change (haltImmediately ++ [.halt] : Machine.Program) ≠ haltImmediately
  decide

example (p : Machine.Program) :
    proof.eval (CompositeRule.compactCode Examples.parameters context.length)
      (fun i code => [(i, ⟨Examples.language.machine (context.claim i).object, code⟩)]) p =
      (Crypto.Proof.plan expanded).run p :=
  congrFun (CompositeRule.code_preserved proof) p

example (ε : Fin 2 → Nat → ℝ≥0∞) (n : Nat) :
    (Examples.interpretation.loss expanded).eval ε n = ε 1 n := rfl

-- The whole certified output retains an actual stopping budget, not only
-- the emitted code. The replacement compiler needs exactly one transition.
noncomputable def witness := Examples.sourceWitness

example : (Examples.interpretation.runWitnesses expanded _ witness).map
    (fun out => out.witness.resources 0) = [1] := rfl

example : (Examples.interpretation.runWitnesses expanded _ witness).map CertifiedOutput.emitted =
    [(1, ⟨Kind.native, haltImmediately⟩)] := by
  erw [Model.runWitnesses_emitted]
  rfl

end Crypto.CompositeExamples
