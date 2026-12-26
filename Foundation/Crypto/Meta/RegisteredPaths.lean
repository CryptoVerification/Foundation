import Foundation.Crypto.Meta.Extraction
import Mathlib.CategoryTheory.PathCategory.Basic

/-! The free category of registered unary reductions. Its morphisms record
the names of primitives in order. Security, emitted programs, and certified
stopping budgets each interpret this same path. -/

namespace CryptoLogic.DerivationTree

universe a b u v w
variable {L : Language.{a, b}} {S : Signature.{u, v, w} L} {Γ : Context S}

/-- Collapse all transport nodes, retaining the original association of
certificates. The terminal identity retains even the hypothesis-only case. -/
def route {X F} (d : DerivationTree S Γ X F) :
    ReductionExpr L X (Γ[d.extract.index]).object :=
  match d with
  | .hypothesis i => .identity (Γ[i]).object
  | .transport r _ premise => .seq r premise.route

/-- The whole certificate agrees, including its budget and loss. -/
theorem route_eval {X F} (d : DerivationTree S Γ X F) :
    d.route.eval S = d.extract.certificate := by
  induction d with
  | hypothesis i => rfl
  | transport r F premise ih =>
      change (r.eval S).comp (premise.route.eval S) =
        (r.eval S).comp premise.extract.certificate
      rw [ih]

end CryptoLogic.DerivationTree

namespace CryptoLogic.Registered

open CategoryTheory
universe a b u v w
set_option backward.isDefEq.respectTransparency false

structure Vertex (L : Language.{a, b}) where
  name : L.Object

instance (L : Language.{a, b}) : Quiver.{b} (Vertex L) where
  Hom X Y := L.Primitive X.name Y.name

def vertex (L : Language.{a, b}) (X : L.Object) : Paths (Vertex L) :=
  (Paths.of _).obj ⟨X⟩

variable {L : Language.{a, b}} {X Y : L.Object}

/-- Flatten the registered expression, erasing identities and parentheses. -/
def path {X Y : L.Object} : ReductionExpr L X Y → (vertex L X ⟶ vertex L Y)
  | .identity _ => 𝟙 _
  | .primitive e => (Paths.of (Vertex L)).map (X := ⟨_⟩) (Y := ⟨_⟩) e
  | .seq f g => path f ≫ path g

def reify {x y : Vertex L} : Quiver.Path x y → ReductionExpr L x.name y.name
  | .nil => .identity _
  | .cons p e => .seq (reify p) (.primitive e)

theorem path_reify {x y : Vertex L} (p : Quiver.Path x y) :
    path (reify p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [reify, path, ih]
    rfl

variable (S : Signature.{u, v, w} L)

def problems : Paths (Vertex L) ⥤ Problem.{u} :=
  Paths.lift {
    obj := fun x : Vertex L => (S.interpret x.name).problem
    map := fun e => (S.certificate e).asHom
  }

def programs (L : Language.{a, b}) : Paths (Vertex L) ⥤ Type :=
  Paths.lift {
    obj := fun _ => Machine.Program
    map := fun e => ↾(L.primitiveCompiler e).run
  }

def bounded : Paths (Vertex L) ⥤ Type :=
  Paths.lift {
    obj := fun _ => BoundedProgram
    map := fun e => ↾(S.certificate e).runBounded
  }

theorem path_problem (r : ReductionExpr L X Y) :
    (problems S).map (path r) = (r.eval S).asHom := by
  induction r with
  | identity => rfl
  | primitive => rfl
  | seq f g hf hg =>
    rw [path, Functor.map_comp, hf, hg]
    rfl

theorem path_program (r : ReductionExpr L X Y) :
    (programs L).map (path r) = ↾r.compiler.run := by
  induction r with
  | identity => rfl
  | primitive => rfl
  | seq f g hf hg =>
    rw [path, Functor.map_comp, hf, hg]
    rfl

theorem path_bounded (r : ReductionExpr L X Y) :
    (bounded S).map (path r) = ↾(r.eval S).runBounded := by
  induction r with
  | identity => rfl
  | primitive => rfl
  | seq f g hf hg =>
    rw [path, Functor.map_comp, hf, hg]
    rfl

theorem path_surjective (p : vertex L X ⟶ vertex L Y) :
    ∃ r : ReductionExpr L X Y, path r = p :=
  ⟨reify (x := (⟨X⟩ : Vertex L)) (y := ⟨Y⟩) p, path_reify (x := (⟨X⟩ : Vertex L)) (y := ⟨Y⟩) p⟩

/-- Erasing the budget after interpreting a path gives the executable
compiler on the original code, even for noncomputable budget certificates. -/
def forgetBudget : bounded S ⟶ programs L where
  app _ := ↾BoundedProgram.program
  naturality x y p := by
    let X := (show Vertex L from x).name
    let Y := (show Vertex L from y).name
    obtain ⟨r, hr⟩ := path_surjective (X := X) (Y := Y) p
    subst p
    rw [path_bounded, path_program]
    apply ConcreteCategory.hom_ext
    intro q
    change (r.eval S).compiler.run q.program = r.compiler.run q.program
    rw [r.eval_compiler S]

variable {S} {Γ : Context S} {F : InstanceFamily (S.interpret X).goal}

noncomputable def selected (d : Derivation S Γ X F) :
    vertex L X ⟶ vertex L (Γ[d.checkedTree.extract.index]).object :=
  path d.checkedTree.route

theorem selected_family (d : Derivation S Γ X F) :
    Problem.families.map ((problems S).map (selected d)) F = (Γ[d.checkedTree.extract.index]).family := by
  rw [selected, path_problem]
  rw [d.checkedTree.route_eval]
  exact d.checkedTree.extract.family_eq

end CryptoLogic.Registered
