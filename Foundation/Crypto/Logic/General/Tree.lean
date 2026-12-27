import Foundation.Crypto.Signature
import Foundation.Crypto.Plan

/-! An interpreted rule tree keeps a semantic family at each node. -/
open Crypto (CodeSystem Language Plan Route Signature)

namespace CryptoLogic.General

universe u v a b
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false

structure Claim {K : CodeSystem} {L : Language.{a, b} K} (S : Signature.{u, v} L) where
  object : L.Object
  family : InstanceFamily (S.interpret object).goal

/-- A finite context indexed by assumption positions. Repeated claims remain distinct. -/
structure Context {K : CodeSystem} {L : Language.{a, b} K} (S : Signature.{u, v} L) where
  length : Nat
  claim : Fin length → Claim S

namespace Context

variable {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L}

@[macro_inline] def machines (Γ : Context S) : Fin Γ.length → K.Machine := fun i => L.machine (Γ.claim i).object

def Valid (Γ : Context S) : Prop := ∀ i, (S.interpret (Γ.claim i).object).Secure (Γ.claim i).family

end Context

inductive Tree {K : CodeSystem} {L : Language.{a, b} K} (S : Signature.{u, v} L) (Γ : Context S) :
    (X : L.Object) → InstanceFamily (S.interpret X).goal → Type (max u a b) where
  | hypothesis (i : Fin Γ.length) : Tree S Γ (Γ.claim i).object (Γ.claim i).family
  | transport {X Y} (r : Route L X Y) (F)
      (child : Tree S Γ Y ((r.eval S).reduction.mapFamily F)) : Tree S Γ X F
  | binary {X Y Z} (e : L.Binary X Y Z) (F)
      (left : Tree S Γ Y ((S.binary e).left.transform.mapFamily F))
      (right : Tree S Γ Z ((S.binary e).right.transform.mapFamily F)) : Tree S Γ X F

namespace Tree

variable {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L} {Γ Δ : Context S}

def plan {X F} : Tree S Γ X F → Plan K Γ.machines (L.machine X)
  | .hypothesis i => .hypothesis i (L.machine (Γ.claim i).object) rfl
  | .transport r _ child => .unary r.compiler child.plan
  | .binary e _ left right => .binary (L.binaryCompilers e).1 (L.binaryCompilers e).2 left.plan right.plan

def substitute {X F} (tree : Tree S Γ X F)
    (replacement : ∀ i, Tree S Δ (Γ.claim i).object (Γ.claim i).family) : Tree S Δ X F :=
  match tree with
  | .hypothesis i => replacement i
  | .transport r F child => .transport r F (child.substitute replacement)
  | .binary e F left right => .binary e F (left.substitute replacement) (right.substitute replacement)

theorem plan_substitute {X F} (tree : Tree S Γ X F)
    (replacement : ∀ i, Tree S Δ (Γ.claim i).object (Γ.claim i).family) :
    (tree.substitute replacement).plan = tree.plan.substitute (fun i => (replacement i).plan) := by
  induction tree with
  | hypothesis i => rfl
  | transport r F child ih => simp only [substitute, plan, Plan.substitute, ih]
  | binary e F left right hl hr => simp only [substitute, plan, Plan.substitute, hl, hr]

end Tree

end CryptoLogic.General
