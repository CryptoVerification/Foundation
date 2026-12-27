import Foundation.Crypto.Refinement
import Foundation.Logic.Polygraph.DiagramNormalization
import Foundation.Crypto.Diagram.Bounds

/-! Every structural three-path preserves the selected tree, exact emitted
code, loss expression, and entire backend-specific execution certificate.
This is stronger than comparing final safety propositions or output laws. -/
namespace Crypto.Diagram

universe u v a b p
set_option linter.checkUnivs false
variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Crypto.Params.{a, b, p} L} {Γ : Crypto.Context P}
  {S : Crypto.Signature.{u, v} L} {X F}
  {d e : Diagram Γ X F}

abbrev StructuralPath (d e : Diagram Γ X F) :=
  Foundation.Logic.Polygraph.Diagram.Cell3 d e

theorem proof_eq (path : StructuralPath d e) : toProof d = toProof e :=
  congrFun path.forest_eq 0

theorem run_path (path : StructuralPath d e) (code : K.Code (L.machine X)) :
    run d code = run e code := by simp only [run, proof_eq path]

theorem tree_path (path : StructuralPath d e) (M : Crypto.Model P S) :
    tree M d = tree M e := by simp only [tree, proof_eq path]

theorem loss_path (path : StructuralPath d e) (M : Crypto.Model P S) :
    loss M d = loss M e := by simp only [loss, proof_eq path]

theorem witnesses_path (path : StructuralPath d e) (M : Crypto.Model P S)
    (A) (W : (S.interpret X).Witness (M.family F) A) :
    runWitnesses M d A W = runWitnesses M e A W := by
  simp only [runWitnesses, proof_eq path]

def normalize (d : Diagram Γ X F) : Diagram Γ X F :=
  Foundation.Logic.Polygraph.Diagram.normalize d

def normalizePath (d : Diagram Γ X F) : StructuralPath d (normalize d) :=
  Foundation.Logic.Polygraph.Diagram.normalizePath d

@[simp] theorem normalize_run (d : Diagram Γ X F) (code : K.Code (L.machine X)) :
    run (normalize d) code = run d code := (run_path (normalizePath d) code).symm

@[simp] theorem normalize_loss (d : Diagram Γ X F) (M : Crypto.Model P S) :
    loss M (normalize d) = loss M d := (loss_path (normalizePath d) M).symm

@[simp] theorem normalize_witnesses (d : Diagram Γ X F)
    (M : Crypto.Model P S) (A) (W : (S.interpret X).Witness (M.family F) A) :
    runWitnesses M (normalize d) A W = runWitnesses M d A W :=
  (witnesses_path (normalizePath d) M A W).symm

open Crypto.Model

theorem structural_refines (path : StructuralPath d e) (M : Crypto.Model P S) :
    Refinement M (toProof d) (toProof e) ∧
    Refinement M (toProof e) (toProof d) ∧
    Resources M (toProof d) (toProof e) Eq := by
  rw [proof_eq path]
  exact ⟨Refinement.refl _ _, Refinement.refl _ _, fun _ _ => rfl⟩

end Crypto.Diagram
