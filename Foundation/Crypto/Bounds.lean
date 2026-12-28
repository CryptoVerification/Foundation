module

public import Foundation.Crypto.Meta.General.ResourceSecurity
public import Foundation.Crypto.Quote

/-!
# Bounds and execution witnesses from proofs

Code extraction and quantitative security from a single proof. At each occurrence the
interpreted tree retains the backend's resource type, stopping proof, and distribution
realization.
-/

@[expose] public section

namespace Crypto
open CryptoLogic

open General
open scoped ENNReal
universe u v a b p

namespace Model

variable {K : CodeSystem} {L : Language.{a, b} K}
  {P : Params.{a, b, p} L} {S : Signature.{u, v} L}

/--
The loss expression obtained by interpreting a proof in `M`, with one variable per hypothesis.
-/
def loss (M : Model P S) {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) : CryptoLogic.LossTree Γ.length := (M.tree d).loss

theorem bounded (M : Model P S) {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) (ε)
    (hε : ∀ i, (S.interpret (Γ.claim i).object).Bounded (M.family (Γ.claim i).family) (ε i)) :
    (S.interpret X).Bounded (M.family F) (fun n => (M.loss d).eval ε n) :=
  (M.tree d).advantage_le ε hε

/-- A two-premise estimate needs one bound for each position. -/
theorem bounded₂ (M : Model P S) {claims : Fin 2 → Claim P} {X F}
    (proof : Proof (P := P) ⟨2, claims⟩ X F) (ε : Fin 2 → Nat → ℝ≥0∞)
    (first : (S.interpret (claims 0).object).Bounded (M.family (claims 0).family) (ε 0))
    (second : (S.interpret (claims 1).object).Bounded (M.family (claims 1).family) (ε 1)) :
    (S.interpret X).Bounded (M.family F) ((M.loss proof).eval ε) :=
  M.bounded proof ε (Fin.forall_fin_two.mpr ⟨first, second⟩)

theorem loss_substitute (M : Model P S) {Γ Δ : Crypto.Context P}
    {A : Claim P} (d : Foundation.Logic.Derivation (presentation P) Γ A)
    (replacement : ∀ i, Foundation.Logic.Derivation (presentation P) Δ (Γ.claim i)) :
    M.loss (d.substitute replacement) =
      (M.loss d).substitute (fun i => M.loss (replacement i)) := by
  erw [loss, M.tree_substitute, General.Tree.loss_substitute]
  rfl

theorem loss_negligible (M : Model P S) {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) (ε) (hε : ∀ i, Negligible (ε i)) :
    Negligible (fun n => (M.loss d).eval ε n) := (M.tree d).loss_negligible ε hε

/-- Transport a witness at the conclusion to an execution witness for each emitted branch. -/
def runWitnesses (M : Model P S) {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) (A)
    (W : (S.interpret X).Witness (M.family F) A) : List (General.CertifiedOutput (M.context Γ)) :=
  (M.tree d).runWitnesses A W

theorem extract_emitted (M : Model P S) {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) (code : K.Code (L.machine X)) :
    (M.tree d).extract.map (fun leaf => (leaf.index.val, (leaf.emitted code).2)) =
      Crypto.Proof.run d code := by
  erw [Crypto.Proof.run, ← M.tree_plan d, ← General.Tree.extract_run, List.map_map]
  rfl

/-- Every actual emitted code is the code in the full resource certificate. -/
theorem runWitnesses_emitted (M : Model P S) {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) (A)
    (W : (S.interpret X).Witness (M.family F) A) :
    (M.runWitnesses d A W).map General.CertifiedOutput.emitted = Crypto.Proof.run d W.code := by
  rw [runWitnesses, General.Tree.runWitnesses_emitted, M.tree_plan]
  rfl

theorem runWitnesses_length (M : Model P S) {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) (A) (W : (S.interpret X).Witness (M.family F) A) :
    (M.runWitnesses d A W).length = (Crypto.Proof.plan d).paths.length := by
  rw [← Crypto.Proof.run_length d W.code, ← M.runWitnesses_emitted d A W, List.length_map]

theorem runWitnesses_ne_nil (M : Model P S) {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) (A) (W : (S.interpret X).Witness (M.family F) A) :
    M.runWitnesses d A W ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [M.runWitnesses_length]
  exact (Crypto.Proof.plan d).paths_pos

end Model

theorem quote_loss {K : CodeSystem} {L : Language.{a, b} K}
    {S : Signature.{u, v} L} {Γ : General.Context S} {X F}
    (t : General.Tree S Γ X F) : (Model.ofSignature S).loss (quote t) = t.loss :=
  congrArg General.Tree.loss (tree_quote t)

/-- Reconstruction preserves the full dependent certificate list: resource
values, stopping proofs and probability-distribution realizations included. -/
theorem quote_runWitnesses {K : CodeSystem} {L : Language.{a, b} K}
    {S : Signature.{u, v} L} {Γ : General.Context S} {X F}
    (t : General.Tree S Γ X F) (A) (W : (S.interpret X).Witness F A) :
    (Model.ofSignature S).runWitnesses (quote t) A W =
      t.runWitnesses A W :=
  congrArg (fun d => General.Tree.runWitnesses d A W) (tree_quote t)

end Crypto
