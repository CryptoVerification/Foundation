import Foundation.Crypto.Logic.General.LegacySyntax
import Foundation.Crypto.Logic.General.Derivation

/-! Interpret native proof trees through the same category of proof diagrams
as machine-indexed trees. The embedding preserves each assumption position. -/
namespace CryptoLogic

universe u v w a b
variable {L : MultiLanguage.{a, b}} {S : MultiSignature.{u, v, w} L} {Γ : Context S.unary}

theorem MultiTree.sound {X F} (t : MultiTree S Γ X F) (hΓ : Γ.Valid) :
    (S.unary.interpret X).Secure F :=
  (General.Legacy.tree t).sound ((General.Legacy.context_valid Γ).mpr hΓ)

theorem MultiDerivation.sound {X F} (d : MultiDerivation S Γ X F) (hΓ : Γ.Valid) :
    (S.unary.interpret X).Secure F := d.checkedTree.sound hΓ

end CryptoLogic
