module

public import Foundation.Crypto.Model
public import Mathlib.Tactic.FinCases

/-!
# Reconstructing syntax from interpreted proofs

Interpreting public parameters as actual instance families gives an exact correspondence between
syntactic proofs and machine-indexed trees. Both directions retain the full rule structure.
-/

@[expose] public section

namespace Crypto
open CryptoLogic

open General
universe u v a b

variable {K : CodeSystem} {L : Language.{a, b} K}

/-- Use instance families as the public parameters of the corresponding language objects. -/
def Params.ofSignature (S : Signature.{u, v} L) : Params L where
  Family := fun X => InstanceFamily (S.interpret X).goal
  unary := fun r => (r.eval S).reduction.mapFamily
  left := fun e => (S.binary e).left.transform.mapFamily
  right := fun e => (S.binary e).right.transform.mapFamily

/-- Interpret the signature's own instance families by the identity map. -/
def Model.ofSignature (S : Signature.{u, v} L) : Model (Params.ofSignature S) S where
  family := fun F => F
  unary := by intros; rfl
  left := by intros; rfl
  right := by intros; rfl

/-- Regard an interpreted context as syntax with instance families as its parameters. -/
def quoteContext {S : Signature.{u, v} L} (Γ : General.Context S) :
    Crypto.Context (Params.ofSignature S) where
  length := Γ.length
  claim i := ⟨(Γ.claim i).object, (Γ.claim i).family⟩

@[simp] theorem context_quote {S : Signature.{u, v} L} (Γ : General.Context S) :
    (Model.ofSignature S).context (quoteContext Γ) = Γ := rfl

/-- Reconstruct proof syntax from an interpreted tree, retaining its instance families. -/
def quote {S : Signature.{u, v} L} {Γ : General.Context S} {X F} :
    General.Tree S Γ X F → Crypto.Proof (quoteContext Γ) X F
  | .hypothesis i => Foundation.Logic.Derivation.hypothesis
      (T := presentation (Params.ofSignature S)) (Γ := quoteContext Γ) i
  | .transport r F child => Crypto.Proof.unary (F := F) r (quote child)
  | .binary e F left right => Crypto.Proof.binary (F := F) e (quote left) (quote right)

theorem tree_quote {S : Signature.{u, v} L} {Γ : General.Context S} {X F}
    (t : General.Tree S Γ X F) : (Model.ofSignature S).tree (quote t) = t := by
  induction t with
  | hypothesis i => rfl
  | transport r F child ih => exact congrArg (General.Tree.transport r F) ih
  | binary e F left right hl hr => exact congrArg₂ (General.Tree.binary e F) hl hr

theorem quote_plan {S : Signature.{u, v} L} {Γ : General.Context S} {X F}
    (t : General.Tree S Γ X F) : Crypto.Proof.plan (quote t) = t.plan := by
  exact ((Model.ofSignature S).tree_plan (quote t)).symm.trans
    (congrArg General.Tree.plan (tree_quote t))

theorem quote_substitute {S : Signature.{u, v} L} {Γ Δ : General.Context S} {X F}
    (t : General.Tree S Γ X F)
    (replacement : ∀ i, General.Tree S Δ (Γ.claim i).object (Γ.claim i).family) :
    quote (t.substitute replacement) = (quote t).substitute (fun i => quote (replacement i)) := by
  induction t with
  | hypothesis i => rfl
  | transport r F child ih =>
      exact congrArg (Crypto.Proof.unary (P := Params.ofSignature S)
        (Γ := quoteContext Δ) (F := F) r) ih
  | binary e F left right hl hr =>
      change Foundation.Logic.Derivation.apply (T := presentation (Params.ofSignature S))
        (Γ := quoteContext Δ) (Rule.binary e F) _ =
        Foundation.Logic.Derivation.apply (T := presentation (Params.ofSignature S))
          (Γ := quoteContext Δ) (Rule.binary e F) _
      apply congrArg (Foundation.Logic.Derivation.apply
        (T := presentation (Params.ofSignature S)) (Γ := quoteContext Δ) (Rule.binary e F))
      funext i
      fin_cases i
      · exact hl
      · exact hr

theorem quote_tree {S : Signature.{u, v} L} {Γ : General.Context S}
    {A : Claim (Params.ofSignature S)}
    (d : Foundation.Logic.Derivation (presentation (Params.ofSignature S)) (quoteContext Γ) A) :
    quote ((Model.ofSignature S).tree d) = d := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun A d => quote ((Model.ofSignature S).tree d) = d)
    (fun _ => rfl) (fun rule children ih => ?_) d
  cases rule with
  | transport r F =>
      change Foundation.Logic.Derivation.apply (T := presentation (Params.ofSignature S))
        (Γ := quoteContext Γ) (Rule.transport r F)
        (fun _ => quote ((Model.ofSignature S).tree (children 0))) = _
      apply congrArg (Foundation.Logic.Derivation.apply
        (T := presentation (Params.ofSignature S)) (Γ := quoteContext Γ) (Rule.transport r F))
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact ih 0
  | binary e F =>
      change Foundation.Logic.Derivation.apply (T := presentation (Params.ofSignature S))
        (Γ := quoteContext Γ) (Rule.binary e F)
        (Fin.cases (motive := fun i => Foundation.Logic.Derivation
          (presentation (Params.ofSignature S)) (quoteContext Γ)
          ((presentation (Params.ofSignature S)).premise (Rule.binary e F) i))
          (quote ((Model.ofSignature S).tree (children 0)))
          (fun _ => quote ((Model.ofSignature S).tree (children 1)))) = _
      apply congrArg (Foundation.Logic.Derivation.apply
        (T := presentation (Params.ofSignature S)) (Γ := quoteContext Γ) (Rule.binary e F))
      funext i
      fin_cases i
      · exact ih 0
      · exact ih 1

end Crypto

namespace CryptoLogic.General.Tree
open Crypto (CodeSystem Language Signature)

universe a b u v

/-- Soundness follows by interpreting the quoted tree in the security model. -/
theorem sound {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L}
    {Γ : Context S} {X F} (tree : Tree S Γ X F) (h : Γ.Valid) : (S.interpret X).Secure F :=
  (Crypto.Model.ofSignature S).sound (Crypto.quote tree) h

end CryptoLogic.General.Tree
