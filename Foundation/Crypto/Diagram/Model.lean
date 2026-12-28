module

public import Foundation.Crypto.Category
public import Foundation.Crypto.Diagram

/-!
# Security semantics of diagrams

Security is transported through the selected reconstructed tree. No security axiom or new
interpretation of an arbitrary compiler is introduced.
-/

@[expose] public section

namespace Crypto

universe u v a b p

namespace Diagram

variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Crypto.Params.{a, b, p} L} {Γ : Crypto.Context P}
  {S : Crypto.Signature.{u, v} L}

/-- Interpret the recovered proof as a tree of certified reductions. -/
def tree (M : Crypto.Model P S) {X F} (d : Diagram Γ X F) :=
  M.tree (toProof d)

/-- The loss expression computed from the recovered proof in the chosen model. -/
def loss (M : Crypto.Model P S) {X F} (d : Diagram Γ X F) :=
  M.loss (toProof d)

theorem sound (M : Crypto.Model P S) {X F} (d : Diagram Γ X F)
    (h : ∀ i, (S.interpret (Γ.claim i).object).Secure (M.family (Γ.claim i).family)) :
    (S.interpret X).Secure (M.family F) :=
  M.map_secure (cell d) h 0

theorem bounded (M : Crypto.Model P S) {X F} (d : Diagram Γ X F)
    (ε) (h : ∀ i, (S.interpret (Γ.claim i).object).Bounded
      (M.family (Γ.claim i).family) (ε i)) :
    (S.interpret X).Bounded (M.family F) (fun n => (loss M d).eval ε n) :=
  M.map_bounded (cell d) ε h 0

@[simp] theorem tree_ofProof (M : Crypto.Model P S) {X F}
    (d : Crypto.Proof Γ X F) : tree M (ofProof d) = M.tree d := by
  simp [tree]

@[simp] theorem loss_ofProof (M : Crypto.Model P S) {X F}
    (d : Crypto.Proof Γ X F) : loss M (ofProof d) = M.loss d := by
  simp [loss]

theorem loss_substitute (M : Crypto.Model P S)
    {Δ : Crypto.Context P} {X F} (d : Diagram Γ X F)
    (replacement : ∀ i, Diagram Δ (Γ.claim i).object (Γ.claim i).family) :
    loss M (substitute d replacement) =
      (loss M d).substitute (fun i => loss M (replacement i)) := by
  simp only [loss, toProof_substitute]
  exact M.loss_substitute _ _

end Diagram
end Crypto
