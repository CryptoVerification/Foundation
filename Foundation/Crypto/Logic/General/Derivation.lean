import Foundation.Crypto.Logic.Presented.Reconstruction

/-! Soundness of the machine-indexed syntax via its exact representation in
the category of contexts. General.Syntax keeps the executable constructors
independent of the security interpretation. -/

namespace CryptoLogic.General

universe u v a b
variable {K : CodeSystem} {L : Language.{a, b} K} {S : Signature.{u, v} L} {Γ : Context S}

namespace Tree

/-- Interpret the registered proof as one morphism, with the actual family
at each assumption position. The inverse round trip is `Presented.tree_quote`. -/
theorem sound {X F} (tree : Tree S Γ X F) (h : Γ.Valid) : (S.interpret X).Secure F :=
  (Presented.interpretation S).sound (Presented.quote tree) h

end Tree

namespace Derivation

theorem sound {X F} (d : Derivation S Γ X F) (h : Γ.Valid) : (S.interpret X).Secure F :=
  d.checkedTree.sound h

end Derivation
end CryptoLogic.General
