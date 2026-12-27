import Foundation.Crypto.Logic.Presented.Category
import Foundation.Crypto.Meta.General.CompilerCategory
import Mathlib.CategoryTheory.PathCategory.Basic

/-! Registered paths for arbitrary machine-indexed languages. A path
forgets parentheses and identities. Its interpretation keeps the actual
code, the execution witness with its own resources, and the loss. -/

namespace CryptoLogic.General.Registered

open CategoryTheory
open scoped ENNReal
universe a b u v
set_option backward.isDefEq.respectTransparency false
set_option linter.checkUnivs false

variable {K : CodeSystem}

structure Vertex (L : Language.{a,b} K) where
  name : L.Object

instance (L : Language.{a,b} K) : Quiver.{b} (Vertex L) where
  Hom X Y := L.Unary X.name Y.name

def vertex (L : Language.{a,b} K) (X : L.Object) : Paths (Vertex L) :=
  (Paths.of _).obj ⟨X⟩

variable {L : Language.{a,b} K} {X Y : L.Object}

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

theorem path_surjective (p : vertex L X ⟶ vertex L Y) :
    ∃ r : ReductionExpr L X Y, path r = p :=
  ⟨reify (x := (⟨X⟩ : Vertex L)) (y := ⟨Y⟩) p,
    path_reify (x := (⟨X⟩ : Vertex L)) (y := ⟨Y⟩) p⟩

def programs (L : Language.{a,b} K) : Paths (Vertex L) ⥤ Type :=
  Paths.lift {
    obj := fun x : Vertex L => K.Code (L.machine x.name)
    map := fun e => ↾(L.unaryCompiler e).run
  }

theorem path_program (r : ReductionExpr L X Y) :
    (programs L).map (path r) = ↾r.compiler.run := by
  induction r with
  | identity => rfl
  | primitive => rfl
  | seq f g hf hg =>
    rw [path, Functor.map_comp, hf, hg]
    rfl

variable (S : Signature.{u,v} L)

/-- One interpretation determines all the semantic projections. -/
def certificates : Paths (Vertex L) ⥤ CertifiedObject.{u,v} K :=
  Paths.lift {
    obj := fun x : Vertex L => CertifiedObject.of (S.interpret x.name)
    map := fun e => (S.unary e).arrow
  }

theorem path_certificate (r : ReductionExpr L X Y) :
    (certificates S).map (path r) = (r.eval S).arrow := by
  induction r with
  | identity => rfl
  | primitive => rfl
  | seq f g hf hg =>
    rw [path, Functor.map_comp, hf, hg]
    rfl

def problems := certificates S ⋙ CertifiedObject.problems K
def witnesses := certificates S ⋙ CertifiedObject.executions K ⋙ ExecutionObject.witnesses K

theorem path_problem (r : ReductionExpr L X Y) :
    (problems S).map (path r) = (r.eval S).asHom := by
  unfold problems
  rw [Functor.comp_map, path_certificate]
  rfl

theorem path_witness (r : ReductionExpr L X Y) (F A)
    (W : (S.interpret X).Witness F A) :
    (witnesses S).map (path r) ⟨F, A, W⟩ =
      ⟨_, _, (r.eval S).mapWitness F A W⟩ := by
  unfold witnesses
  rw [Functor.comp_map, path_certificate]
  rfl

/-- Compiling after forgetting resources gives the same code as forgetting
the witness after its certified transformation, also across machines. -/
def emitted : witnesses S ⟶ programs L ⋙ uliftFunctor.{max u v, 0} where
  app _ := ↾fun x => ULift.up x.2.2.code
  naturality x y p := by
    let X := (show Vertex L from x).name
    let Y := (show Vertex L from y).name
    obtain ⟨r, hr⟩ := path_surjective (X := X) (Y := Y) p
    subst p
    apply ConcreteCategory.hom_ext
    rintro ⟨F, A, W⟩
    change ULift.up (((witnesses S).map (path r) ⟨F, A, W⟩).2.2.code) =
      ULift.up ((programs L).map (path r) W.code)
    rw [path_witness, path_program]
    exact congrArg ULift.up ((r.eval S).code_eq F A W |>.trans
      (congrArg (fun c => c.run W.code) (r.eval_compiler S)))

end CryptoLogic.General.Registered

namespace CryptoLogic.General
universe a b u v p
open CategoryTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option linter.checkUnivs false

variable {K : CodeSystem} {L : Language.{a,b} K} {S : Signature.{u,v} L}
  {Γ : Context S} {X : L.Object} {F : InstanceFamily (S.interpret X).goal}

/-- A single leaf forces all rules on the way to it to be unary. No
global restriction on the language's binary rules is necessary. The
extracted transform includes the complete dependent witness action. -/
theorem Tree.single_path (t : Tree S Γ X F) (h : t.plan.paths.length = 1) :
    ∃ (i : Fin Γ.length) (r : ReductionExpr L X (Γ.claim i).object)
      (e : (r.eval S).reduction.mapFamily F = (Γ.claim i).family),
      t.plan.first = i ∧ t.extract = [⟨i, (r.eval S).toTransform, e⟩] ∧
      ∀ ε n, t.loss.eval ε n = (r.eval S).reduction.loss.eval n (ε i n) := by
  induction t with
  | hypothesis i => exact ⟨i, .identity _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | transport r F child ih =>
      simp only [plan, Plan.paths_unary, List.length_map] at h
      obtain ⟨i, q, e, hi, hq, he⟩ := ih h
      refine ⟨i, r.seq q, e, hi, ?_, ?_⟩
      · rw [extract, hq]
        rfl
      · intro ε n
        rw [loss, LossTree.eval, he]
        rfl
  | binary e F l r _ _ =>
      have hl := l.plan.paths_pos
      have hr := r.plan.paths_pos
      simp only [plan, Plan.paths_binary, List.length_append, List.length_map] at h
      omega

namespace Registered

/-- A one-output proof in the context category exists exactly when a
registered path reaches the right family at some assumption position. -/
theorem single_iff_path :
    (∃ f : Presented.Proof (Presented.quoteContext Γ) X F,
      ((Presented.compile (Presented.parameters S)).map f (0 : Fin 1)).paths.length = 1) ↔
    ∃ (i : Fin Γ.length) (p : vertex L X ⟶ vertex L (Γ.claim i).object),
      Problem.families.map ((problems S).map p) F = (Γ.claim i).family := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨t, rfl⟩ := (Presented.treeEquiv Γ X F).surjective f
    rw [Presented.treeEquiv_plan] at hf
    obtain ⟨i, r, he, _, _, _⟩ := t.single_path hf
    refine ⟨i, path r, ?_⟩
    rw [path_problem]
    exact he
  · rintro ⟨i, p, hp⟩
    obtain ⟨r, rfl⟩ := path_surjective p
    rw [path_problem] at hp
    change (r.eval S).reduction.mapFamily F = (Γ.claim i).family at hp
    have hn : ∃ t : Tree S Γ (Γ.claim i).object ((r.eval S).reduction.mapFamily F),
        t.plan.paths.length = 1 := by
      rw [hp]
      exact ⟨.hypothesis i, rfl⟩
    obtain ⟨t, ht⟩ := hn
    refine ⟨Presented.treeEquiv Γ X F (.transport r F t), ?_⟩
    rw [Presented.treeEquiv_plan]
    simpa only [Tree.plan, Plan.paths_unary, List.length_map] using ht

end Registered
end CryptoLogic.General

namespace CryptoLogic.Presented.Interpretation
open General General.Registered
open scoped ENNReal
universe a b u v p
set_option backward.isDefEq.respectTransparency false
set_option linter.checkUnivs false

variable {K : CodeSystem} {L : General.Language.{a,b} K} {P : Parameters.{a,b,p} L}
  {S : General.Signature.{u,v} L} {Γ : Presented.Context P} {X : L.Object} {F : P.Family X}

/-- One path accounts simultaneously for the assumption position, the
emitted program, the whole execution witness, and the numerical loss.
The statement applies to symbolic public parameters before specialization. -/
theorem single_output (M : Interpretation P S) (d : Presented.Derivation P Γ X F)
    (h : (Derivation.plan d).paths.length = 1) :
    ∃ (i : Fin Γ.length) (r : General.ReductionExpr L X (Γ.claim i).object)
      (e : (r.eval S).reduction.mapFamily (M.family F) = M.family (Γ.claim i).family),
      (∀ code, Derivation.run d code =
        [(i.val, ⟨L.machine (Γ.claim i).object, (Registered.programs L).map (path r) code⟩)]) ∧
      (∀ A W, M.runWitnesses d A W =
        [(⟨i, (r.eval S).toTransform, e⟩ :
          General.BranchLeaf (M.context Γ) X (M.family F)).runWitness A W]) ∧
      ∀ ε n, (M.loss d).eval ε n = (r.eval S).reduction.loss.eval n (ε i n) := by
  obtain ⟨i, r, e, _, ht, hl⟩ := (M.tree d).single_path (by rw [M.tree_plan]; exact h)
  refine ⟨i, r, e, ?_, ?_, hl⟩
  · intro code
    rw [← M.extract_emitted, ht, path_program]
    simp only [List.map_cons, List.map_nil, General.BranchLeaf.emitted]
    change [(i.val, (⟨_, (r.eval S).compiler.run code⟩ : Sigma K.Code))] = _
    rw [r.eval_compiler S]
    rfl
  · intro A W
    rw [runWitnesses, General.Tree.runWitnesses, ht]
    rfl

/-- When only one position is used, soundness needs just that premise. -/
theorem secure_of_single (M : Interpretation P S) (d : Presented.Derivation P Γ X F)
    (h : (Derivation.plan d).paths.length = 1)
    (valid : let c := Γ.claim (Derivation.plan d).first
             (S.interpret c.object).Secure (M.family c.family)) :
    (S.interpret X).Secure (M.family F) := by
  have hs : (S.interpret (Γ.claim (M.tree d).plan.first).object).Secure
      (M.family (Γ.claim (M.tree d).plan.first).family) := by
    rw [M.tree_plan]
    exact valid
  obtain ⟨i, r, e, hi, _⟩ := (M.tree d).single_path (by rw [M.tree_plan]; exact h)
  rw [hi] at hs
  apply (r.eval S).secure
  rw [e]
  exact hs

end CryptoLogic.Presented.Interpretation
