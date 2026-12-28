module

public import Foundation.Examples.CryptoLogic

meta import Foundation.Examples.CryptoLogic

/-!
# Multiple interpretations of a registered path

The same registered path can be read as code or as a transformation
of certified executions. Only the second reading needs a signature.
-/

@[expose] public section

namespace CryptoLogic.Examples
open Machine Machine.Examples CategoryTheory
open General.Registered


def nested : Crypto.Proof context .source () :=
  .unary first
    (.unary second targetHypothesis)

/-- The two transports and the single composite step have identical
executions, including the actual stopping budget and the realization. -/
theorem nested_witnesses (A) (W : (signature.interpret .source).Witness bitFamily A) :
    interpretation.runWitnesses nested A W = interpretation.runWitnesses proof A W := rfl

theorem registered_composite (p : Program) (m : Nat) :
    path (first.seq (second.seq (.identity _))) = path route ∧
    (programs language).map (path route) p = haltImmediately ∧
    ((witnesses signature).map (path route) ⟨_, _, sourceWitness⟩).2.2.resources m = 1 := by
  erw [path_program, path_witness]
  exact ⟨rfl, rfl, rfl⟩

/-- The path criterion constructs a proof with exactly one output in
the semantic context, at the family specified by the selected position. -/
example :
    ∃ f : Crypto.Arrow (Crypto.quoteContext (interpretation.context context))
      .source bitFamily,
      ((Crypto.compile (Crypto.Params.ofSignature signature)).map f
        (0 : Fin 1)).paths.length = 1 := by
  apply single_iff_path.mpr
  refine ⟨⟨1, by change 1 < 2; decide⟩, path route, ?_⟩
  erw [path_problem]
  rfl

example (p : Program) :
    Crypto.Proof.run nested p = Crypto.Proof.run proof p := rfl

example (ε : Fin 2 → Nat → ENNReal) (n : Nat) :
    (interpretation.loss nested).eval ε n = ε 1 n := rfl

def recovered : Crypto.Route language .source .target :=
  reify (x := (⟨.source⟩ : Vertex language)) (y := ⟨.target⟩) (path route)

/-- info: true -/
#guard_msgs in
#eval BEq.beq (α := Program) (recovered.compiler.run randomOutputBit) haltImmediately

example : (Crypto.Proof.plan ElGamal.PrimeOrderRepresentation.logicDerivation).paths.length =
    1 := by
  rw [ElGamal.PrimeOrderRepresentation.logicDerivation_paths]
  rfl

end CryptoLogic.Examples
