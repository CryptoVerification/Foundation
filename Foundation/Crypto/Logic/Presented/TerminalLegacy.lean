import Foundation.Crypto.Meta.General.TerminalExtraction

/-! Interpret the original unary and binary presentation inside the extended
calculus. Equality of public families can affect witness types, so its
transport is made explicit. -/
namespace CryptoLogic.Presented.Terminal

open General
open scoped ENNReal
universe a b p u v
set_option backward.isDefEq.respectTransparency false

variable {K : CodeSystem} {L : General.Language.{a,b} K}
  {P : Parameters.{a,b,p} L} {S : General.Signature.{u,v} L} (M : Interpretation P S)

def interpreted (c : Claim P) : Experiment K (machine P c) :=
  ⟨S.interpret c.object, M.family c.family⟩

def ordinaryBranch : ∀ r i, Branch (interpreted M ((ordinary P).conclusion r))
    (interpreted M ((ordinary P).premise r i)) ((ordinary P).compiler r i)
  | .transport e F => fun _ =>
    Branch.certified (e.eval S).toTransform (M.unary e F) (e.eval_compiler S)
      (e.eval S).reduction.loss (e.eval S).negligible
  | .binary e F => Fin.cases
    (Branch.certified (S.binary e).left (M.left e F) (S.left_compiler e)
      (S.binary e).leftLoss (S.binary e).leftNegligible)
    (fun _ => Branch.certified (S.binary e).right (M.right e F) (S.right_compiler e)
      (S.binary e).rightLoss (S.binary e).rightNegligible)

def ordinarySemantics : Semantics (ordinary P) (interpreted M) where
  branch := ordinaryBranch M
  terminal r h := by cases r <;> contradiction
  positive r _ p n := by
    cases r with
    | transport e F =>
      rw [Fin.sum_univ_one]
      simp only [ordinaryBranch, Branch.certified_advantage]
      exact (e.eval S).reduction.advantageProfile_le (M.family F) p.1 n
    | binary e F =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [ordinaryBranch, Fin.cases_zero, Fin.cases_succ, Branch.certified_advantage]
      exact (S.binary e).advantage_le (M.family F) p.1 n

private theorem loss_cast {Γ : General.Context S} {X} {F G : InstanceFamily (S.interpret X).goal}
    (h : F = G) (tree : General.Tree S Γ X F) :
    (h ▸ tree : General.Tree S Γ X G).loss = tree.loss := by cases h; rfl

/-- The two semantics give identical losses at every environment, with
arbitrary, possibly nonlinear, registered loss functions. -/
theorem ordinary_loss {Γ : Presented.Context P} {a : Claim P}
    (d : (ordinary P).Proof Γ a) (ε : Fin Γ.length → Nat → ℝ≥0∞) (n : Nat) :
    (ordinarySemantics M).loss d ε n = (M.tree d).loss.eval ε n := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun a d => (ordinarySemantics M).loss d ε n = (M.tree d).loss.eval ε n)
    (fun _ => rfl) (fun r children ih => ?_) d
  cases r with
  | transport e F =>
    change (∑ i : Fin 1, (e.eval S).reduction.loss.eval n
      ((ordinarySemantics M).loss (children i) ε n)) =
        (e.eval S).reduction.loss.eval n
          ((M.unary e F ▸ M.tree (children 0)).loss.eval ε n)
    rw [Fin.sum_univ_one, ih 0, loss_cast]
  | binary e F =>
    change (∑ i : Fin 2, (ordinaryBranch M (Presented.Rule.binary e F) i).loss.eval n
      ((ordinarySemantics M).loss (children i) ε n)) =
        (S.binary e).leftLoss.eval n ((M.left e F ▸ M.tree (children 0)).loss.eval ε n) +
        (S.binary e).rightLoss.eval n ((M.right e F ▸ M.tree (children 1)).loss.eval ε n)
    rw [Fin.sum_univ_two, ih 0, ih 1, loss_cast, loss_cast]
    rfl

/-- A derivation built only from ordinary rules does not silently acquire
terminal witnesses when interpreted in the new calculus. -/
theorem ordinary_endpoints {Γ : Presented.Context P} {a : Claim P}
    (d : (ordinary P).Proof Γ a) (p : (interpreted M a).Packet) :
    (ordinarySemantics M).endpoints d p = [] := by
  cases (ordinarySemantics M).endpoints d p with
  | nil => rfl
  | cons endpoint _ =>
    obtain ⟨r,h,_⟩ := endpoint
    cases r <;> contradiction

theorem ordinary_run_ne_nil {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (code : K.Code (L.machine X)) :
    Rules.run (R := ordinary P) d code ≠ [] := by
  rw [ordinary_run, Presented.Derivation.run, Ne, List.map_eq_nil_iff]
  exact (Presented.Derivation.plan d).run_ne_nil code

/-- Every terminal of the union belongs to the new part. -/
def ordinary_extend_realized {R : Rules K (machine P)} {N : Semantics R (interpreted M)}
    (E : N.Realized) : ((ordinarySemantics M).extend N).Realized := by
  intro r h
  cases r with
  | inl r => cases r <;> contradiction
  | inr r => exact E r h

end CryptoLogic.Presented.Terminal
