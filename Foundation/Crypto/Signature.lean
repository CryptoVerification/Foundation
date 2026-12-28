module

public import Foundation.Crypto.Language
public import Foundation.Crypto.Logic.General.Execution

/-!
# Interpretations of cryptographic rules

A signature assigns a security problem to each object and a certificate to each rule, including
agreement with the compiler in the language.
-/

@[expose] public section

namespace Crypto

open CryptoLogic.General

universe u v a b

-- Interpreted goals and their execution resources have independent universes.
set_option linter.checkUnivs false in
/--
Assign security objects to machine indices and certified reductions to rules, agreeing with the
language's compilers.
-/
structure Signature {K : CodeSystem} (L : Language.{a, b} K) where
  /-- Give each language object a security interpretation on its designated machine. -/
  interpret : ∀ X, SecurityObject.{u, v} K (L.machine X)
  /-- Interpret a primitive unary rule by a certified reduction. -/
  unary : ∀ {X Y}, L.Unary X Y → CertifiedReduction (interpret X) (interpret Y)
  /-- The reduction uses the compiler specified in the language. -/
  unary_compiler : ∀ {X Y} (e : L.Unary X Y), (unary e).compiler = L.unaryCompiler e
  /-- Interpret a binary rule by certified transformations with a joint advantage bound. -/
  binary : ∀ {X Y Z}, L.Binary X Y Z →
    CertifiedBinaryReduction (interpret X) (interpret Y) (interpret Z)
  /-- The first transformation uses the language's left compiler. -/
  left_compiler : ∀ {X Y Z} (e : L.Binary X Y Z), (binary e).left.compiler = (L.binaryCompilers e).1
  /-- The second transformation uses the language's right compiler. -/
  right_compiler : ∀ {X Y Z} (e : L.Binary X Y Z),
    (binary e).right.compiler = (L.binaryCompilers e).2

namespace Route

variable {K : CodeSystem} {L : Language.{a, b} K}

/-- Interpret a route by composing the certified reductions assigned to its primitive steps. -/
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
