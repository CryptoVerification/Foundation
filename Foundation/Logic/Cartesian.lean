module

public import Foundation.Logic.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Cartesian structure of models and translations

Finite products in semantics and under a change of presentation. The parallel operator of the
polygraph is the product of arrows for the chosen concatenation cones. This result only concerns
logical contexts.
-/

@[expose] public section

namespace Foundation.Logic
open CategoryTheory CategoryTheory.Limits
open Polygraph (Cell)
open Polygraph.Context (append append_left append_right)

universe j r v k s u w
variable {T : Presentation.{j, r}} {U : Presentation.{k, s}}
variable {Γ Δ Γ' Δ' : Context T}

namespace Model

/-- Two independently supplied environments for the two subcontexts. -/
def join (M : Model.{j, r, v} T) (a : M.Env Γ) (b : M.Env Δ) : M.Env (append Γ Δ) :=
  Fin.addCases
    (fun i => (append_left Γ Δ i).symm ▸ a i)
    (fun i => (append_right Γ Δ i).symm ▸ b i)

private theorem uncast (M : Model.{j, r, v} T) {A B : T.Judgment}
    (e : A = B) (x : M.Carrier A) :
    (e.symm ▸ (e ▸ x : M.Carrier B) : M.Carrier A) = x := by cases e; rfl

theorem join_fst (M : Model.{j, r, v} T) (a : M.Env Γ) (b : M.Env Δ) :
    Cell.eval M (Context.fst Γ Δ) (M.join a b) = a := by
  rw [Context.fst, Cell.eval_ofDiagram]
  funext i
  change (append_left Γ Δ i ▸ M.join a b (Fin.castAdd Δ.length i) : M.Carrier _) = _
  rw [join, Fin.addCases_left]
  exact M.uncast (append_left Γ Δ i).symm (a i)

theorem join_snd (M : Model.{j, r, v} T) (a : M.Env Γ) (b : M.Env Δ) :
    Cell.eval M (Context.snd Γ Δ) (M.join a b) = b := by
  rw [Context.snd, Cell.eval_ofDiagram]
  funext i
  change (append_right Γ Δ i ▸ M.join a b (Fin.natAdd Γ.length i) : M.Carrier _) = _
  rw [join, Fin.addCases_right]
  exact M.uncast (append_right Γ Δ i).symm (b i)

theorem join_eta (M : Model.{j, r, v} T) (e : M.Env (append Γ Δ)) :
    M.join (Cell.eval M (Context.fst Γ Δ) e) (Cell.eval M (Context.snd Γ Δ) e) = e := by
  rw [Context.fst, Context.snd, Cell.eval_ofDiagram, Cell.eval_ofDiagram]
  funext i
  refine Fin.addCases (motive := fun i =>
    M.join _ _ i = e i) (fun k => ?_) (fun k => ?_) i
  · rw [join, Fin.addCases_left]
    exact M.uncast (append_left Γ Δ k) _
  · rw [join, Fin.addCases_right]
    exact M.uncast (append_right Γ Δ k) _

theorem eval_tensor (M : Model.{j, r, v} T) (f : Γ ⟶ Δ) (g : Γ' ⟶ Δ')
    (e : M.Env (append Γ Γ')) :
    Cell.eval M (Cell.tensor f g) e =
      M.join (Cell.eval M f (Cell.eval M (Context.fst Γ Γ') e))
        (Cell.eval M g (Cell.eval M (Context.snd Γ Γ') e)) := by
  rw [Context.fst, Context.snd, Cell.eval_ofDiagram, Cell.eval_ofDiagram]
  exact Cell.eval_tensor M f g e

/-- The interpreted projections exhibit a binary product even when
the carriers live in Prop. -/
def appendLimit (M : Model.{j, r, v} T) (Γ Δ : Context T) :
    IsLimit (BinaryFan.mk (M.semantics.map (Context.fst Γ Δ))
      (M.semantics.map (Context.snd Γ Δ))) := by
  refine BinaryFan.isLimitMk (fun s => ↾fun x =>
    PLift.up (M.join (s.fst x).down (s.snd x).down)) ?_ ?_ ?_
  · intro s
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg PLift.up (M.join_fst (s.fst x).down (s.snd x).down)
  · intro s
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg PLift.up (M.join_snd (s.fst x).down (s.snd x).down)
  · intro s m h k
    apply ConcreteCategory.hom_ext
    intro x
    rw [← h, ← k]
    exact congrArg PLift.up (M.join_eta (m x).down).symm

end Model

namespace Context

theorem tensor_fst (f : Γ ⟶ Δ) (g : Γ' ⟶ Δ') :
    Cell.tensor f g ≫ fst Δ Δ' = fst Γ Γ' ≫ f := by
  apply (Cell.eq_iff_all_models _ _).mpr
  intro M e
  change Cell.eval M (Cell.seq _ _) e = Cell.eval M (Cell.seq _ _) e
  rw [Cell.eval_seq, Cell.eval_seq, M.eval_tensor, M.join_fst]

theorem tensor_snd (f : Γ ⟶ Δ) (g : Γ' ⟶ Δ') :
    Cell.tensor f g ≫ snd Δ Δ' = snd Γ Γ' ≫ g := by
  apply (Cell.eq_iff_all_models _ _).mpr
  intro M e
  change Cell.eval M (Cell.seq _ _) e = Cell.eval M (Cell.seq _ _) e
  rw [Cell.eval_seq, Cell.eval_seq, M.eval_tensor, M.join_snd]

theorem tensor_eq_pair (f : Γ ⟶ Δ) (g : Γ' ⟶ Δ') :
    Cell.tensor f g = pair (fst Γ Γ' ≫ f) (snd Γ Γ' ≫ g) := by
  rw [← tensor_fst f g, ← tensor_snd f g, pair_eta]

/-- Check preservation on the explicit cones. No choice of a product object
in the target category is needed. -/
theorem preservesProducts {C : Type u} [Category.{w} C] (F : Context T ⥤ C)
    (empty : IsTerminal (F.obj (Context.empty T)))
    (binary : ∀ A B, IsLimit (BinaryFan.mk (F.map (fst A B)) (F.map (snd A B)))) :
    PreservesFiniteProducts F := by
  let : PreservesLimit (Functor.empty.{0} (Context T)) F :=
    preservesLimit_of_preserves_limit_cone (emptyTerminal T)
      ((isLimitMapConeEmptyConeEquiv F _).symm empty)
  let : PreservesLimitsOfShape (Discrete.{0} PEmpty) F :=
    preservesLimitsOfShape_pempty_of_preservesTerminal F
  let : PreservesLimitsOfShape (Discrete WalkingPair) F := by
    constructor
    intro K
    let A := K.obj ⟨WalkingPair.left⟩
    let B := K.obj ⟨WalkingPair.right⟩
    let : PreservesLimit (Limits.pair A B) F := preservesLimit_of_preserves_limit_cone
      (appendLimit A B) ((isLimitMapConeBinaryFanEquiv F _ _).symm (binary A B))
    apply preservesLimit_of_iso_diagram F (diagramIsoPair K).symm
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal F

end Context

instance Model.preservesFiniteProducts (M : Model.{j, r, v} T) :
    PreservesFiniteProducts M.semantics := by
  refine Context.preservesProducts _ ?_ M.appendLimit
  refine IsTerminal.ofUniqueHom (fun _ => ↾fun _ => PLift.up fun i => Fin.elim0 i) ?_
  intro X f
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg PLift.up (funext fun i => Fin.elim0 i)

namespace Translation

/-- A term for each translated output is an environment for the pulled-back
free model. Evaluating in this model is simultaneous substitution. -/
abbrev terms (f : Translation T U) (W : Context U) :=
  f.pullback (Model.termModel U W)

private theorem eval_terms {W V : Context U} {A : U.Judgment}
    (d : Derivation U V A) (e : Polygraph.Forest W V) :
    d.eval (Model.termModel U W) e = d.substitute e := by
  induction d with
  | hypothesis => rfl
  | apply rule children ih => exact congrArg (Derivation.apply rule) (funext ih)

/-- Composing into a translated context evaluates the forest in the pulled-back term model. -/
theorem comp_forest (f : Translation T U) {W : Context U}
    (m : W ⟶ f.contexts.obj Γ) (d : Γ ⟶ Δ) :
    Cell.forest (m ≫ f.contexts.map d) = Cell.eval (f.terms W) d m.forest := by
  rw [Context.forest_comp]
  change (fun i => ((Cell.ofForest (T := U) (Γ := Γ.map f.judgment) (Δ := Δ.map f.judgment)
    (fun j => f.translate (d.forest j))).forest i).substitute m.forest) = _
  rw [Cell.forest_ofForest]
  funext i
  exact (eval_terms (f.translate (d.forest i)) m.forest).symm.trans
    (f.eval_translate _ _ (d.forest i))

/-- The translated projections still exhibit the translated concatenation as a product. -/
def appendLimit (f : Translation T U) (Γ Δ : Context T) :
    IsLimit (BinaryFan.mk (f.contexts.map (Context.fst Γ Δ))
      (f.contexts.map (Context.snd Γ Δ))) := by
  refine BinaryFan.isLimitMk (fun c => Cell.ofForest
    ((f.terms c.pt).join (Γ := Γ) (Δ := Δ) c.fst.forest c.snd.forest)) ?_ ?_ ?_
  · intro c
    apply Cell.ext
    erw [f.comp_forest, Cell.forest_ofForest, Model.join_fst]
    rfl
  · intro c
    apply Cell.ext
    erw [f.comp_forest, Cell.forest_ofForest, Model.join_snd]
    rfl
  · intro c m h k
    apply Cell.ext
    erw [Cell.forest_ofForest, ← h, ← k, f.comp_forest, f.comp_forest]
    exact ((f.terms c.pt).join_eta (Γ := Γ) (Δ := Δ) m.forest).symm

instance preservesFiniteProducts (f : Translation T U) : PreservesFiniteProducts f.contexts := by
  refine Context.preservesProducts _ ?_ f.appendLimit
  exact IsTerminal.ofUniqueHom (fun _ => Cell.ofForest fun i => Fin.elim0 i)
    (fun _ _ => Cell.ext (funext fun i => Fin.elim0 i))

end Translation
end Foundation.Logic
