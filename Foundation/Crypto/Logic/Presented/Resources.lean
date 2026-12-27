import Foundation.Crypto.Logic.Presented.Reconstruction
import Foundation.Crypto.Meta.General.Metatheory

/-! Code extraction and quantitative security from a single proof.
At each occurrence the interpreted tree retains the backend's resource
type, stopping proof, and distribution realization. -/
namespace CryptoLogic.Presented

open General
open scoped ENNReal
universe u v a b p
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false

namespace Derivation

variable {K : CodeSystem} {L : General.Language.{a,b} K}
  {P : Parameters.{a,b,p} L} {Γ : Presented.Context P} {X F}

theorem run_length (d : Presented.Derivation P Γ X F) (code : K.Code (L.machine X)) :
    (run d code).length = (plan d).paths.length := by
  rw [run, List.length_map, Plan.run_length]

theorem run_ne_nil (d : Presented.Derivation P Γ X F) (code : K.Code (L.machine X)) :
    run d code ≠ [] := by
  rw [run, Ne, List.map_eq_nil_iff]
  exact (plan d).run_ne_nil code

end Derivation

namespace Interpretation

variable {K : CodeSystem} {L : General.Language.{a, b} K}
  {P : Parameters.{a, b, p} L} {S : General.Signature.{u, v} L}

def loss (M : Interpretation P S) {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) : CryptoLogic.LossTree Γ.length := (M.tree d).loss

theorem bounded (M : Interpretation P S) {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (ε)
    (hε : ∀ i, (S.interpret (Γ.claim i).object).Bounded (M.family (Γ.claim i).family) (ε i)) :
    (S.interpret X).Bounded (M.family F) (fun n => (M.loss d).eval ε n) :=
  (M.tree d).advantage_le ε hε

theorem loss_substitute (M : Interpretation P S) {Γ Δ : Presented.Context P}
    {A : Claim P} (d : Foundation.Logic.Derivation (presentation P) Γ A)
    (replacement : ∀ i, Foundation.Logic.Derivation (presentation P) Δ (Γ.claim i)) :
    M.loss (d.substitute replacement) =
      (M.loss d).substitute (fun i => M.loss (replacement i)) := by
  rw [loss, M.tree_substitute, General.Tree.loss_substitute]
  rfl

theorem loss_negligible (M : Interpretation P S) {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (ε) (hε : ∀ i, Negligible (ε i)) :
    Negligible (fun n => (M.loss d).eval ε n) := (M.tree d).loss_negligible ε hε

def runWitnesses (M : Interpretation P S) {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (A)
    (W : (S.interpret X).Witness (M.family F) A) : List (General.CertifiedOutput (M.context Γ)) :=
  (M.tree d).runWitnesses A W

theorem extract_emitted (M : Interpretation P S) {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (code : K.Code (L.machine X)) :
    (M.tree d).extract.map (fun leaf => (leaf.index.val, (leaf.emitted code).2)) =
      Presented.Derivation.run d code := by
  rw [Presented.Derivation.run, ← M.tree_plan d, ← General.Tree.extract_run, List.map_map]
  rfl

/-- Every actual emitted code is the code in the full resource certificate. -/
theorem runWitnesses_emitted (M : Interpretation P S) {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (A)
    (W : (S.interpret X).Witness (M.family F) A) :
    (M.runWitnesses d A W).map General.CertifiedOutput.emitted = Presented.Derivation.run d W.code := by
  rw [runWitnesses, General.Tree.runWitnesses_emitted, M.tree_plan]
  rfl

theorem runWitnesses_length (M : Interpretation P S) {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (A) (W : (S.interpret X).Witness (M.family F) A) :
    (M.runWitnesses d A W).length = (Presented.Derivation.plan d).paths.length := by
  rw [← Presented.Derivation.run_length d W.code, ← M.runWitnesses_emitted d A W, List.length_map]

theorem runWitnesses_ne_nil (M : Interpretation P S) {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (A) (W : (S.interpret X).Witness (M.family F) A) :
    M.runWitnesses d A W ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [M.runWitnesses_length]
  exact (Presented.Derivation.plan d).paths_pos

end Interpretation

theorem quote_loss {K : CodeSystem} {L : General.Language.{a, b} K}
    {S : General.Signature.{u, v} L} {Γ : General.Context S} {X F}
    (t : General.Tree S Γ X F) : (interpretation S).loss (quote t) = t.loss := by
  rw [Interpretation.loss, tree_quote]

/-- Reconstruction preserves the full dependent certificate list: resource
values, stopping proofs and probability-distribution realizations included. -/
theorem quote_runWitnesses {K : CodeSystem} {L : General.Language.{a, b} K}
    {S : General.Signature.{u, v} L} {Γ : General.Context S} {X F}
    (t : General.Tree S Γ X F) (A) (W : (S.interpret X).Witness F A) :
    (interpretation S).runWitnesses (quote t) A W =
      t.runWitnesses A W := by
  rw [Interpretation.runWitnesses, tree_quote]

end CryptoLogic.Presented
