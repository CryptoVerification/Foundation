import Foundation.Crypto.Language
import Foundation.Crypto.Logic.General.Execution

/-! A signature assigns a security problem to each object and a certificate
to each rule, including agreement with the compiler in the language. -/
namespace Crypto

open CryptoLogic.General

universe u v a b
set_option backward.isDefEq.respectTransparency false

-- Interpreted goals and their execution resources have independent universes.
set_option linter.checkUnivs false in
structure Signature {K : CodeSystem} (L : Language.{a, b} K) where
  interpret : ∀ X, SecurityObject.{u, v} K (L.machine X)
  unary : ∀ {X Y}, L.Unary X Y → CertifiedReduction (interpret X) (interpret Y)
  unary_compiler : ∀ {X Y} (e : L.Unary X Y), (unary e).compiler = L.unaryCompiler e
  binary : ∀ {X Y Z}, L.Binary X Y Z → CertifiedBinaryReduction (interpret X) (interpret Y) (interpret Z)
  left_compiler : ∀ {X Y Z} (e : L.Binary X Y Z), (binary e).left.compiler = (L.binaryCompilers e).1
  right_compiler : ∀ {X Y Z} (e : L.Binary X Y Z), (binary e).right.compiler = (L.binaryCompilers e).2

namespace Route

variable {K : CodeSystem} {L : Language.{a, b} K}

def eval {X Y} (r : Route L X Y) (S : Signature.{u, v} L) :
    CertifiedReduction (S.interpret X) (S.interpret Y) :=
  match r with
  | .identity X => CertifiedReduction.id (S.interpret X)
  | .primitive e => S.unary e
  | .seq first second => (first.eval S).comp (second.eval S)

theorem eval_compiler {X Y} (r : Route L X Y) (S : Signature.{u, v} L) :
    (r.eval S).compiler = r.compiler := by
  induction r with
  | identity X => rfl
  | primitive e => exact S.unary_compiler e
  | seq first second hFirst hSecond =>
      change Compiler.comp (first.eval S).compiler (second.eval S).compiler = _
      rw [hFirst, hSecond]
      rfl

end Route

end Crypto
