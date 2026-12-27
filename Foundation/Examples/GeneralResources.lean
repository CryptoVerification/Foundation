import Foundation.Examples.GeneralExecution
import Foundation.Examples.PRGLogic

/-! Concrete witnesses pass through the common API without erasing their
backend's resource predicates. Binary contraction retains both certificates. -/
namespace CryptoLogic.General.ResourceExamples

open Backends Foundation.Symmetric Foundation.Probability
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Both output records carry the precise witness from the registered
branch. The native and masking machines retain their own execution laws. -/
theorem mixed_witnesses (A) (W : (Examples.objects .plain).Witness Examples.family A) :
    Examples.interpretation.runWitnesses Examples.mixed A W =
      [⟨(0 : Fin 2), A, W⟩,
       ⟨(1 : Fin 2), _, Examples.retainAndMask.right.mapWitness Examples.family A W⟩] := rfl

theorem mixed_emitted :
    (Examples.interpretation.runWitnesses Examples.mixed _ Examples.sourceWitness).map
      CertifiedOutput.emitted =
      [(0, ⟨Kind.native, [.randomBit .output, .halt]⟩),
       (1, ⟨Kind.masking, .masked true [.randomBit .output, .halt]⟩)] :=
  (Examples.interpretation.runWitnesses_emitted Examples.mixed _ Examples.sourceWitness).trans
    (Examples.mixed_run _)

/-- Inserting an identity proof at each position preserves the complete
witness records and the numerical loss of both branches. -/
theorem substituted_witnesses (A) (W : (Examples.objects .plain).Witness Examples.family A) :
    Examples.interpretation.runWitnesses Examples.substituted A W =
      Examples.interpretation.runWitnesses Examples.mixed A W := rfl

theorem substituted_loss (ε : Fin 2 → Nat → ℝ≥0∞) (n : Nat) :
    (Examples.interpretation.loss Examples.substituted).eval ε n = ε 0 n + ε 1 n := rfl

-- Every returned witness is over the family at its exact context position.
example {Γ : Presented.Context Examples.parameters}
    (out : CertifiedOutput (Examples.interpretation.context Γ)) :
    (Examples.signature.interpret (Γ.claim out.index).object).execution.ExecutesWithin
      (Examples.interpretation.family (Γ.claim out.index).family) out.witness.code out.witness.resources :=
  out.witness.executes

example {Γ : Presented.Context Examples.parameters}
    (out : CertifiedOutput (Examples.interpretation.context Γ)) :
    (Examples.signature.interpret (Γ.claim out.index).object).execution.Realizes
      (Examples.interpretation.family (Γ.claim out.index).family) out.adversary
        out.witness.code out.witness.resources :=
  out.witness.realizes

/-- The interactive proof transports the entire execution certificate. -/
theorem oracle_witnesses (A) (W : (Examples.objects .oracleSource).Witness (fun _ => ()) A) :
    Examples.interpretation.runWitnesses Examples.oracle A W =
      [⟨(0 : Fin 1), _, (Examples.signature.unary Examples.Unary.relax).mapWitness _ A W⟩] := rfl

theorem oracle_emitted :
    (Examples.interpretation.runWitnesses Examples.oracle _ Examples.oracleWitness).map
      CertifiedOutput.emitted = [(0, ⟨Kind.interactive, CryptoOracle.Examples.adaptiveCode⟩)] :=
  (Examples.interpretation.runWitnesses_emitted Examples.oracle _ Examples.oracleWitness).trans
    (Examples.oracle_run _)

example : (Examples.interpretation.runWitnesses Examples.oracle _ Examples.oracleWitness).length = 1 := by
  rw [oracle_witnesses]
  rfl

noncomputable def prgWitness (G : Generator) (F : InstanceFamily G.encryptionGoal) :=
  PRG.nativeWitness (Foundation.Symmetric.Examples.randomWitness G F)

-- Sharing a single assumption preserves two independently certified programs.
example (G : Generator) (F : InstanceFamily G.encryptionGoal) :
    ((Generator.Presented.interpretation G (fun _ => 2) F).runWitnesses
      Generator.Presented.proof _ (prgWitness G F)).map CertifiedOutput.emitted =
    [(0, ⟨Kind.masking, .masked false [.randomBit .output, .halt]⟩),
     (0, ⟨Kind.masking, .masked true [.randomBit .output, .halt]⟩)] := by
  rw [CryptoLogic.Presented.Interpretation.runWitnesses_emitted]
  exact Generator.Presented.run _

example (G : Generator) (F : InstanceFamily G.encryptionGoal) :
    ((Generator.Presented.interpretation G (fun _ => 2) F).runWitnesses
      Generator.Presented.proof _ (prgWitness G F)).length = 2 := rfl

example (G : Generator) (F : InstanceFamily G.encryptionGoal) :
    (Generator.Presented.interpretation G (fun _ => 2) F).runWitnesses
      Generator.Presented.proof _ (prgWitness G F) ≠ [] := List.cons_ne_nil _ _

-- The same replacement contributes to the total loss at both occurrences.
example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (ε : Fin 1 → Nat → ℝ≥0∞) (n : Nat) :
    ((Generator.Presented.interpretation G t F).loss Generator.Presented.proof).eval ε n =
      2 * ε 0 n := Generator.Presented.loss G t F ε n

-- With two open positions, the programs instead retain their distinct addresses.
example (G : Generator) (F : InstanceFamily G.encryptionGoal) :
    ((Generator.Presented.interpretation G (fun _ => 2) F).runWitnesses
      Generator.Presented.twoProof _ (prgWitness G F)).map CertifiedOutput.emitted =
    [(0, ⟨Kind.masking, .masked false [.randomBit .output, .halt]⟩),
     (1, ⟨Kind.masking, .masked true [.randomBit .output, .halt]⟩)] := by
  rw [CryptoLogic.Presented.Interpretation.runWitnesses_emitted]
  exact Generator.Presented.twoRun _

-- One concrete negligible bound implies asymptotic security inside precisely
-- the fixed resource class; this does not quantify over all running times.
example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal)
    (ε : Nat → ℝ≥0∞)
    (h : (prgMaskingObject G (G.reductionTime t)).Bounded F ε) (hε : Negligible ε) :
    (prgNativeObject G t).Secure F :=
  Generator.Presented.secure G t F (h.asymptotic hε)

-- Quoting the interpreted proof and evaluating the resulting syntax
-- recovers this particular two-premise tree, including both certificates.
example (G : Generator) (t : Nat → Nat) (F : InstanceFamily G.encryptionGoal) :
    let tree := (Generator.Presented.interpretation G t F).tree Generator.Presented.twoProof
    (Presented.interpretation (Generator.Logic.signature G t)).tree (Presented.quote tree) = tree :=
  Presented.tree_quote _

end CryptoLogic.General.ResourceExamples
