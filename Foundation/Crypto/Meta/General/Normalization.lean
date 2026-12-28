module

public import Foundation.Crypto.Bounds
public import Foundation.Crypto.Normalize

/-!
# Normalization of certified compiler chains

Compiler normalization preserves the original execution witnesses.
-/

@[expose] public section

open Crypto (CodeSystem Compiler Language Plan Signature)

namespace CryptoLogic.General

universe u v a b

namespace CertifiedTransform

variable {K : CodeSystem} {m n : K.Machine}
  {X : SecurityObject.{u, v} K m} {Y : SecurityObject.{u, v} K n}

/-- Normalize the compiler while retaining the transformation and its witness map. -/
def normalize (T : CertifiedTransform X Y) : CertifiedTransform X Y where
  transform := T.transform
  compiler := T.compiler.normalize
  mapWitness := T.mapWitness
  code_eq := by intro F A W; rw [Compiler.normalize_run]; exact T.code_eq F A W

theorem normalize_witness (T : CertifiedTransform X Y) (F A W) :
    T.normalize.mapWitness F A W = T.mapWitness F A W := rfl

end CertifiedTransform

variable {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L}
  {Γ : Context S} {X : L.Object} {F : InstanceFamily (S.interpret X).goal}

/-- Normalize the compiler of a branch without changing its hypothesis position. -/
def BranchLeaf.normalize (leaf : BranchLeaf Γ X F) : BranchLeaf Γ X F :=
  ⟨leaf.index, leaf.transform.normalize, leaf.family_eq⟩

theorem Tree.normalize_paths (t : Tree S Γ X F) :
    (t.extract.map BranchLeaf.normalize).map BranchLeaf.packedCompiler =
      Plan.normalizePaths t.plan.paths := by
  rw [← t.extract_compilers, Plan.normalizePaths, List.map_map, List.map_map]
  rfl

/-- Each normalized branch transports the exact witness of the proof,
including its resources and realization, at the same assumption position. -/
theorem Tree.normalize_witnesses (t : Tree S Γ X F) (A)
    (W : (S.interpret X).Witness F A) :
    (t.extract.map BranchLeaf.normalize).map (fun leaf => leaf.runWitness A W) =
      t.runWitnesses A W := by
  rw [List.map_map]
  rfl

end CryptoLogic.General

namespace Crypto
open CryptoLogic

open General
universe a b p u v
variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Params.{a, b, p} L} {S : Crypto.Signature.{u, v} L}
  {Γ : Crypto.Context P} {X : L.Object} {F : P.Family X}

theorem Model.normalized_emitted (M : Model P S)
    (d : Crypto.Proof Γ X F) (A) (W : (S.interpret X).Witness (M.family F) A) :
    (M.runWitnesses d A W).map CertifiedOutput.emitted = Proof.runNormalized d W.code := by
  rw [Proof.runNormalized_eq, M.runWitnesses_emitted]

end Crypto
