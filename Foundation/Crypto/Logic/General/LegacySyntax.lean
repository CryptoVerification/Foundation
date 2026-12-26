import Foundation.Crypto.Logic.General.Backends
import Foundation.Crypto.Logic.General.Syntax
import Foundation.Crypto.Logic.MultiSyntax

/-! The old API embeds into the common execution-model kernel. Its exact
instance families, security classes, source code, and resource certificates
are retained. Legacy callers need not change their declarations. -/
namespace CryptoLogic.General.Legacy

open Backends

universe u v w a b

set_option backward.isDefEq.respectTransparency false

variable {L : CryptoLogic.MultiLanguage.{a, b}}

def language (L : CryptoLogic.MultiLanguage.{a, b}) : General.Language.{a, max a b} system where
  Object := L.unary.Object
  machine := fun _ => .native
  Unary := CryptoLogic.ReductionExpr L.unary
  unaryCompiler := fun e => .primitive (.native e.compiler)
  Binary := fun X Y Z => ULift.{max a b} (L.Binary X Y Z)
  binaryCompilers := fun e =>
    (.primitive (.native (L.compilers e.down).1), .primitive (.native (L.compilers e.down).2))

def signature (S : CryptoLogic.MultiSignature.{u, v, w} L) : General.Signature (language L) where
  interpret := fun X => nativeObject (S.unary.interpret X)
  unary := fun e => Native.reduction (e.eval S.unary)
  unary_compiler := by intro X Y e; simp only [Native.reduction, language]; rw [e.eval_compiler S.unary]
  binary := fun e => Native.binary (S.binary e.down)
  left_compiler := by intro X Y Z e; simp only [Native.binary, Native.transform, language]; rw [S.left_compiler e.down]
  right_compiler := by intro X Y Z e; simp only [Native.binary, Native.transform, language]; rw [S.right_compiler e.down]

@[macro_inline] def context {S : CryptoLogic.MultiSignature.{u, v, w} L} (Γ : CryptoLogic.Context S.unary) :
    General.Context (signature S) where
  length := Γ.length
  claim := fun i => ⟨(Γ[i]).object, (Γ[i]).family⟩

/-- Preserve the old context's exact finite positions and assertions. -/
theorem context_valid {S : CryptoLogic.MultiSignature.{u, v, w} L}
    (Γ : CryptoLogic.Context S.unary) : (context Γ).Valid ↔ Γ.Valid := Iff.rfl

def expression {X Y} (r : CryptoLogic.ReductionExpr L.unary X Y) :
    General.ReductionExpr (language L) X Y := .primitive r

theorem expression_reduction {S : CryptoLogic.MultiSignature.{u, v, w} L} {X Y}
    (r : CryptoLogic.ReductionExpr L.unary X Y) :
    ((expression r).eval (signature S)).reduction = (r.eval S.unary).reduction := rfl

theorem expression_run {X Y} (r : CryptoLogic.ReductionExpr L.unary X Y) (code : Machine.Program) :
    (expression r).compiler.run code = r.compiler.run code := rfl

/-- Conversion of semantic trees permits use of the same generalized
soundness and extraction kernel for every previously registered reduction. -/
def tree {S : CryptoLogic.MultiSignature.{u, v, w} L} {Γ : CryptoLogic.Context S.unary} {X F} :
    CryptoLogic.MultiTree S Γ X F → General.Tree (signature S) (context Γ) X F
  | .hypothesis i => General.Tree.hypothesis (S := signature S) (Γ := context Γ) i
  | .transport r F child =>
      General.Tree.transport (S := signature S) (Γ := context Γ) (expression r) F (tree child)
  | .binary e F left right =>
      General.Tree.binary (S := signature S) (Γ := context Γ) (ULift.up e) F (tree left) (tree right)

end CryptoLogic.General.Legacy
