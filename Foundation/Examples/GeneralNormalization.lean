import Foundation.Crypto.Meta.General.Normalization
import Foundation.Examples.GeneralResources

namespace CryptoLogic.General.NormalizationExamples

open Backends Foundation.Symmetric
set_option backward.isDefEq.respectTransparency false

def nodes {m n} : Compiler system m n → Nat
  | .identity _ => 1
  | .primitive _ => 1
  | .comp first second => 1 + nodes first + nodes second

/-- Left-associated composition and identities on both sides of a machine
change normalize into the same ordered two-primitive chain. -/
def redundant : Compiler system Kind.native Kind.masking :=
  .comp
    (.comp (.identity _) (.primitive (.native (.suffix [.halt]))))
    (.comp (.identity _) (.comp (.primitive (.mask true)) (.identity _)))

example : redundant.normalize =
    .comp (.primitive (.native (.suffix [.halt]))) (.primitive (.mask true)) := rfl

/-- info: (9, 3, 2) -/
#guard_msgs in
#eval (nodes redundant, nodes redundant.normalize, redundant.chain.length)

/-- info: true -/
#guard_msgs in
#eval
  let output : Machine.Masking.Code := redundant.normalize.run [.randomBit .output, .halt]
  output == .masked true [.randomBit .output, .halt, .halt]

-- Binary contraction still returns two codes for the same assumption.
/-- info: true -/
#guard_msgs in
#eval
  let p := Foundation.Symmetric.Examples.testProgram
  Foundation.Symmetric.LogicExamples.programs
    (Presented.Derivation.runNormalized Generator.Presented.proof p) ==
    [(0, .masked false p), (0, .masked true p)]

-- Each path loses its terminal identity while the target instructions stay intact.
/-- info: ([3, 3], [1, 1]) -/
#guard_msgs in
#eval
  let paths := (CryptoLogic.Presented.Derivation.plan Generator.Presented.proof).paths
  (paths.map (fun (_, ⟨_, c⟩) => nodes c),
    (Plan.normalizePaths paths).map (fun (_, ⟨_, c⟩) => nodes c))

-- Interactive compilation is supported by the same normalizer.
/-- info: true -/
#guard_msgs in
#eval (Presented.Derivation.runNormalized Examples.oracle CryptoOracle.Examples.adaptiveCode).map
    (fun (i, c) => (i, Examples.summary c)) == [(0, Kind.interactive, false, 4)]

example (p : Machine.Program) :
    Presented.Derivation.runNormalized Generator.Presented.proof p =
      Presented.Derivation.run Generator.Presented.proof p :=
  Presented.Derivation.runNormalized_eq _ _

-- Each optimized branch yields the complete original execution certificate.
example (G : Generator) (F : InstanceFamily G.encryptionGoal) :
    let M := Generator.Presented.interpretation G (fun _ => 2) F
    (((M.tree Generator.Presented.proof).extract.map BranchLeaf.normalize).map
      (fun leaf => leaf.runWitness _ (ResourceExamples.prgWitness G F))) =
      M.runWitnesses Generator.Presented.proof _ (ResourceExamples.prgWitness G F) :=
  Tree.normalize_witnesses _ _ _

example :
    (Examples.interpretation.runWitnesses Examples.oracle _ Examples.oracleWitness).map
      CertifiedOutput.emitted =
      Presented.Derivation.runNormalized Examples.oracle Examples.oracleWitness.code :=
  Examples.interpretation.normalized_emitted _ _ _

example :
    let paths := (Presented.Derivation.plan Generator.Presented.proof).paths
    Plan.normalizePaths (Plan.normalizePaths paths) = Plan.normalizePaths paths :=
  Plan.normalizePaths_idempotent _

end CryptoLogic.General.NormalizationExamples
