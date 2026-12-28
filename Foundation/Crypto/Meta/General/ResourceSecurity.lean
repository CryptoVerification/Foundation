module

public import Foundation.Crypto.Meta.General.Extraction

/-!
# Resources and security of extracted branches

Concrete security and executable-output certificates for every backend. Resource bounds are
those of the security objects; no common time unit is introduced. Each certificate belongs to
the given interpreted proof tree.
-/

@[expose] public section

open Crypto (CodeSystem Language Signature)

namespace CryptoLogic.General

universe u v a b
open scoped ENNReal

namespace SecurityObject

variable {K : CodeSystem} {m : K.Machine}

theorem Bounded.mono {X : SecurityObject.{u, v} K m} {F ε δ}
    (h : X.Bounded F ε) (hεδ : ∀ n, ε n ≤ δ n) : X.Bounded F δ := by
  intro A hA n
  exact (h A hA n).trans (hεδ n)

theorem Bounded.asymptotic {X : SecurityObject.{u, v} K m} {F ε}
    (h : X.Bounded F ε) (hε : Negligible ε) : X.Secure F :=
  SecureOnWithin.of_boundedBy h hε

namespace Witness

/-- Transport an execution witness across an equality of instance families. -/
def reindex {X : SecurityObject.{u, v} K m} {F G : InstanceFamily X.goal}
    {A : AdversaryFamily X.goal F} (W : X.Witness F A) (h : F = G) :
    Sigma (fun B : AdversaryFamily X.goal G => X.Witness G B) :=
  h ▸ ⟨A, W⟩

@[simp] theorem reindex_code {X : SecurityObject.{u, v} K m} {F G : InstanceFamily X.goal}
    {A : AdversaryFamily X.goal F} (W : X.Witness F A) (h : F = G) :
    (W.reindex h).2.code = W.code := by cases h; rfl

end Witness

end SecurityObject

variable {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L}

/-- A target adversary and its full backend-specific execution certificate,
indexed by the original context position. Repeated positions are retained. -/
structure CertifiedOutput (Γ : Context S) where
  /-- The hypothesis served by this output. -/
  index : Fin Γ.length
  /-- The resulting adversary for the hypothesis at `index`. -/
  adversary : AdversaryFamily (S.interpret (Γ.claim index).object).goal (Γ.claim index).family
  /-- Evidence that the output program implements this admissible adversary. -/
  witness : (S.interpret (Γ.claim index).object).Witness (Γ.claim index).family adversary

namespace CertifiedOutput

variable {Γ : Context S}

/-- Read the hypothesis index, machine and code from the certified output. -/
def emitted (out : CertifiedOutput Γ) : Nat × Sigma K.Code :=
  (out.index.val, ⟨L.machine (Γ.claim out.index).object, out.witness.code⟩)

end CertifiedOutput

namespace BranchLeaf

variable {Γ : Context S}

/-- Transport to the precise context family, without weakening the resource
bound or discarding the realization and admissibility proofs. -/
def runWitness {X F} (leaf : BranchLeaf Γ X F) (A)
    (W : (S.interpret X).Witness F A) : CertifiedOutput Γ := by
  let target := (leaf.transform.mapWitness F A W).reindex leaf.family_eq
  exact ⟨leaf.index, target.1, target.2⟩

theorem runWitness_emitted {Γ : Context S} {X F} (leaf : BranchLeaf Γ X F) (A)
    (W : (S.interpret X).Witness F A) :
    (leaf.runWitness A W).emitted = (leaf.index.val, (leaf.emitted W.code).2) := by
  change (leaf.index.val, (⟨L.machine (Γ.claim leaf.index).object,
      ((leaf.transform.mapWitness F A W).reindex leaf.family_eq).2.code⟩ : Sigma K.Code)) = _
  rw [SecurityObject.Witness.reindex_code, leaf.transform.code_eq]
  rfl

end BranchLeaf

namespace Tree

variable {Γ : Context S}

/--
Propagate the source witness to every hypothesis occurrence, retaining its resource certificate.
-/
def runWitnesses {X F} (t : Tree S Γ X F) (A)
    (W : (S.interpret X).Witness F A) : List (CertifiedOutput Γ) :=
  t.extract.map fun leaf => leaf.runWitness A W

theorem runWitnesses_emitted {X F} (t : Tree S Γ X F) (A)
    (W : (S.interpret X).Witness F A) :
    (t.runWitnesses A W).map CertifiedOutput.emitted =
      (t.plan.run W.code).map (fun (i, packed) => (i.val, packed)) := by
  rw [runWitnesses, ← t.extract_run W.code, List.map_map, List.map_map]
  exact List.map_congr_left fun leaf _ => leaf.runWitness_emitted A W

end Tree
end CryptoLogic.General
