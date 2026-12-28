module

public import Foundation.Crypto.Logic.General.Tree
public import Foundation.Crypto.Meta.LossTree

/-!
# Extracting executable branches from rule trees

Each leaf records its hypothesis position and the transformation that reaches it. Extraction
relates the resulting compilers, execution witnesses and bounds to the original tree.
-/

@[expose] public section

open Crypto (CodeSystem Compiler Language Plan Signature)

namespace CryptoLogic.General

universe u v a b

variable {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L}

/-- A typed certificate for each hypothesis occurrence. The target code type
is the exact machine attached to that context position. -/
structure BranchLeaf (Γ : Context S) (X : L.Object)
    (F : InstanceFamily (S.interpret X).goal) where
  /-- The position at which the branch reaches a hypothesis. -/
  index : Fin Γ.length
  /-- The certified transformation accumulated along this branch. -/
  transform : CertifiedTransform (S.interpret X) (S.interpret (Γ.claim index).object)
  /-- The accumulated map reaches the instance family at the selected position. -/
  family_eq : transform.transform.mapFamily F = (Γ.claim index).family

namespace BranchLeaf

variable {Γ : Context S}

/-- Extend a leaf's transformation at its source by one certified transformation. -/
def prepend {X Y F} (T : CertifiedTransform (S.interpret X) (S.interpret Y))
    (leaf : BranchLeaf Γ Y (T.transform.mapFamily F)) : BranchLeaf Γ X F :=
  ⟨leaf.index, T.comp leaf.transform, leaf.family_eq⟩

/-- The hypothesis position and typed compiler stored at a certified leaf. -/
def packedCompiler {X F} (leaf : BranchLeaf Γ X F) : Plan.Path K Γ.length (L.machine X) :=
  (leaf.index, ⟨L.machine (Γ.claim leaf.index).object, leaf.transform.compiler⟩)

/-- Run the leaf's compiler and tag the result with its target machine and hypothesis position. -/
def emitted {X F} (leaf : BranchLeaf Γ X F) (code : K.Code (L.machine X)) :
    Plan.Output K Γ.length :=
  (leaf.index, ⟨L.machine (Γ.claim leaf.index).object, leaf.transform.compiler.run code⟩)

/-- Full execution guarantees are retained in the backend's original units. -/
theorem compiler_executes {X F} (leaf : BranchLeaf Γ X F) (A)
    (W : (S.interpret X).Witness F A) :
    (S.interpret (Γ.claim leaf.index).object).execution.ExecutesWithin
      (leaf.transform.transform.mapFamily F) (leaf.transform.compiler.run W.code)
      (leaf.transform.mapWitness F A W).resources := leaf.transform.compiler_executes F A W

theorem compiler_realizes {X F} (leaf : BranchLeaf Γ X F) (A)
    (W : (S.interpret X).Witness F A) :
    (S.interpret (Γ.claim leaf.index).object).execution.Realizes
      (leaf.transform.transform.mapFamily F) (leaf.transform.transform.mapAdversaryFamily F A)
      (leaf.transform.compiler.run W.code) (leaf.transform.mapWitness F A W).resources :=
  leaf.transform.compiler_realizes F A W

end BranchLeaf

namespace Tree

variable {Γ Δ : Context S}

/-- List the certified leaves of the interpreted tree in branch order. -/
def extract {X F} : Tree S Γ X F → List (BranchLeaf Γ X F)
  | .hypothesis i => [⟨i, CertifiedTransform.id _, rfl⟩]
  | .transport r _ child => child.extract.map (BranchLeaf.prepend (r.eval S).toTransform)
  | .binary e _ left right =>
      (left.extract.map (BranchLeaf.prepend (S.binary e).left)) ++
      (right.extract.map (BranchLeaf.prepend (S.binary e).right))

theorem extract_compilers {X F} (tree : Tree S Γ X F) :
    tree.extract.map BranchLeaf.packedCompiler = tree.plan.paths := by
  induction tree with
  | hypothesis i => rfl
  | transport r F child ih =>
      simp only [extract, plan, Plan.paths_unary]
      rw [← ih]
      erw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro leaf _
      change (leaf.index, (⟨L.machine (Γ.claim leaf.index).object,
        Compiler.comp (r.eval S).compiler leaf.transform.compiler⟩ : Sigma (Compiler K _))) =
        (leaf.index, (⟨L.machine (Γ.claim leaf.index).object,
          Compiler.comp r.compiler leaf.transform.compiler⟩ : Sigma (Compiler K _)))
      rw [r.eval_compiler S]
  | binary e F left right hl hr =>
      simp only [extract, plan, Plan.paths_binary, List.map_append, List.map_map]
      rw [← hl, ← hr, List.map_map, List.map_map]
      apply congrArg₂ (· ++ ·)
      · apply List.map_congr_left
        intro leaf _
        change (leaf.index, (⟨L.machine (Γ.claim leaf.index).object,
          Compiler.comp (S.binary e).left.compiler leaf.transform.compiler⟩ :
            Sigma (Compiler K _))) =
          (leaf.index, (⟨L.machine (Γ.claim leaf.index).object,
            Compiler.comp (L.binaryCompilers e).1 leaf.transform.compiler⟩ : Sigma (Compiler K _)))
        rw [S.left_compiler e]
      · apply List.map_congr_left
        intro leaf _
        change (leaf.index, (⟨L.machine (Γ.claim leaf.index).object,
          Compiler.comp (S.binary e).right.compiler leaf.transform.compiler⟩ :
            Sigma (Compiler K _))) =
          (leaf.index, (⟨L.machine (Γ.claim leaf.index).object,
            Compiler.comp (L.binaryCompilers e).2 leaf.transform.compiler⟩ : Sigma (Compiler K _)))
        rw [S.right_compiler e]

/-- Record how the tree combines the quantitative bounds at its hypotheses. -/
def loss {X F} : Tree S Γ X F → CryptoLogic.LossTree Γ.length
  | .hypothesis i => .hypothesis i
  | .transport r _ child => .unary (r.eval S).reduction.loss child.loss
  | .binary e _ left right =>
      .binary (S.binary e).leftLoss (S.binary e).rightLoss left.loss right.loss

theorem loss_negligible {X F} (tree : Tree S Γ X F) (ε) (hε : ∀ i, Negligible (ε i)) :
    Negligible (fun n => tree.loss.eval ε n) := by
  induction tree with
  | hypothesis i => exact hε i
  | transport r F child ih => exact (r.eval S).negligible _ ih
  | binary e F left right hl hr =>
      exact ((S.binary e).leftNegligible _ hl).add ((S.binary e).rightNegligible _ hr)

theorem advantage_le {X F} (tree : Tree S Γ X F) (ε)
    (hε : ∀ i, BoundedByOnWithin (S.interpret (Γ.claim i).object).goal
      (S.interpret (Γ.claim i).object).adversaries (Γ.claim i).family (ε i)) :
    ∀ A, (S.interpret X).adversaries.admissible F A →
      ∀ n, advantageProfile (S.interpret X).goal F A n ≤ tree.loss.eval ε n := by
  induction tree with
  | hypothesis i => exact hε i
  | transport r F child ih => exact (r.eval S).bounded F (child.loss.eval ε) ih
  | binary e F left right hl hr =>
      exact (S.binary e).bounded F (left.loss.eval ε) (right.loss.eval ε) hl hr

theorem loss_substitute {X F} (tree : Tree S Γ X F)
    (replacement : ∀ i, Tree S Δ (Γ.claim i).object (Γ.claim i).family) :
    (tree.substitute replacement).loss = tree.loss.substitute (fun i => (replacement i).loss) := by
  induction tree with
  | hypothesis i => rfl
  | transport r F child ih => simp only [substitute, loss, CryptoLogic.LossTree.substitute, ih]
  | binary e F left right hl hr =>
      simp only [substitute, loss, CryptoLogic.LossTree.substitute, hl, hr]

/-- The occurrence order, machine tags and programs are those of the plan. -/
theorem extract_run {X F} (t : Tree S Γ X F) (code : K.Code (L.machine X)) :
    t.extract.map (fun leaf => leaf.emitted code) = t.plan.run code := by
  rw [← t.plan.paths_run code, ← t.extract_compilers, List.map_map]
  rfl

end Tree
end CryptoLogic.General
