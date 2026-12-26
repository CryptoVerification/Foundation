import Foundation.Crypto.Meta.RegisteredPaths

namespace CryptoLogic

universe u v w a b

variable {L : Language.{a, b}} {S : Signature.{u, v, w} L}

/-- All explicitly supplied security hypotheses hold in the interpretation. -/
def Context.Valid (Γ : Context S) : Prop :=
  ∀ i : Fin Γ.length, (S.interpret (Γ[i]).object).Secure (Γ[i]).family

namespace Derivation

/-- Pull security back along the path of registered primitives. Its endpoint
is the position computed by the executable syntax, even if Γ has repeats. -/
theorem sound_of_selected {Γ : Context S} {X F} (d : Derivation S Γ X F)
    (h : (S.interpret (Γ[d.extract.index]).object).Secure (Γ[d.extract.index]).family) :
    (S.interpret X).Secure F := by
  apply Problem.secure_pull ((Registered.problems S).map (Registered.selected d)) F
  change (S.interpret (Γ[d.checkedTree.extract.index]).object).Secure
    (Problem.families.map ((Registered.problems S).map (Registered.selected d)) F)
  rw [Registered.selected_family]
  have hi : d.extract.index = d.checkedTree.extract.index := by
    rw [d.extract_index, d.checkedTree.extract_index, d.checkedTree_code]
  exact Eq.mp (congrArg (fun i : Fin Γ.length =>
    (S.interpret (Γ[i]).object).Secure (Γ[i]).family) hi) h

/-- Evaluate the selected input of the path in the supplied environment. -/
theorem sound {Γ : Context S} {X F} (d : Derivation S Γ X F)
    (hΓ : Γ.Valid) : (S.interpret X).Secure F :=
  d.sound_of_selected (hΓ d.extract.index)

end Derivation
end CryptoLogic
