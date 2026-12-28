module

public import Foundation.Crypto.Plan
public import Foundation.Crypto.Signature

/-!
# Trees of certified reductions

An interpreted rule tree keeps a semantic family at each node.
-/

@[expose] public section

open Crypto (CodeSystem Language Plan Route Signature)

namespace CryptoLogic.General

universe u v a b

/-- An interpreted language object paired with a family of instances of its security goal. -/
structure Claim {K : CodeSystem} {L : Language.{a, b} K} (S : Signature.{u, v} L) where
  /-- The goal named by this claim. -/
  object : L.Object
  /-- Concrete public instances of the interpreted goal. -/
  family : InstanceFamily (S.interpret object).goal

/-- A finite context indexed by assumption positions. Repeated claims remain distinct. -/
structure Context {K : CodeSystem} {L : Language.{a, b} K} (S : Signature.{u, v} L) where
  /-- The number of positions available for hypotheses. -/
  length : Nat
  /-- The claim at each position, including repeated occurrences. -/
  claim : Fin length → Claim S

namespace Context

variable {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L}

/-- Map each position of the interpreted context to the corresponding machine. -/
@[macro_inline] def machines (Γ : Context S) : Fin Γ.length → K.Machine :=
  fun i => L.machine (Γ.claim i).object

/-- Every claim in the context is secure on its specified family of instances. -/
def Valid (Γ : Context S) : Prop := ∀ i, (S.interpret (Γ.claim i).object).Secure (Γ.claim i).family

end Context

/-- A derivation annotated with the instance family used at each node. -/
inductive Tree {K : CodeSystem} {L : Language.{a, b} K} (S : Signature.{u, v} L) (Γ : Context S) :
    (X : L.Object) → InstanceFamily (S.interpret X).goal → Type (max u a b) where
  /-- Discharge the current goal with the hypothesis at position `i`. -/
  | hypothesis (i : Fin Γ.length) : Tree S Γ (Γ.claim i).object (Γ.claim i).family
  /-- Prove the premise obtained by following a unary route. -/
  | transport {X Y} (r : Route L X Y) (F)
      (child : Tree S Γ Y ((r.eval S).reduction.mapFamily F)) : Tree S Γ X F
  /-- Prove both premises with the public instances prescribed by the binary rule. -/
  | binary {X Y Z} (e : L.Binary X Y Z) (F)
      (left : Tree S Γ Y ((S.binary e).left.transform.mapFamily F))
      (right : Tree S Γ Z ((S.binary e).right.transform.mapFamily F)) : Tree S Γ X F

namespace Tree

variable {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L} {Γ Δ : Context S}

/-- Extract the branching compiler plan by forgetting the semantic families. -/
def plan {X F} : Tree S Γ X F → Plan K Γ.machines (L.machine X)
  | .hypothesis i => .hypothesis i (L.machine (Γ.claim i).object) rfl
  | .transport r _ child => .unary r.compiler child.plan
  | .binary e _ left right =>
      .binary (L.binaryCompilers e).1 (L.binaryCompilers e).2 left.plan right.plan

/-- Replace every hypothesis leaf with the supplied tree for its claim. -/
def substitute {X F} (tree : Tree S Γ X F)
    (replacement : ∀ i, Tree S Δ (Γ.claim i).object (Γ.claim i).family) : Tree S Δ X F :=
  match tree with
  | .hypothesis i => replacement i
  | .transport r F child => .transport r F (child.substitute replacement)
  | .binary e F left right =>
      .binary e F (left.substitute replacement) (right.substitute replacement)

theorem plan_substitute {X F} (tree : Tree S Γ X F)
    (replacement : ∀ i, Tree S Δ (Γ.claim i).object (Γ.claim i).family) :
    (tree.substitute replacement).plan = tree.plan.substitute (fun i => (replacement i).plan) := by
  induction tree with
  | hypothesis i => rfl
  | transport r F child ih => simp only [substitute, plan, Plan.substitute, ih]
  | binary e F left right hl hr => simp only [substitute, plan, Plan.substitute, hl, hr]

end Tree

end CryptoLogic.General
