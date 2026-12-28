module

public import Foundation.Logic.Polygraph.Category
public import Foundation.Logic.Polygraph.Translation
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Types.Basic

/-!
# The category of contexts

The context category is the polygraph's existing category of two-cells. Its forest equivalence
gives executable representatives. Composition is simultaneous cut and models act on whole
contexts.
-/

@[expose] public section

namespace Foundation.Logic

open CategoryTheory
open Polygraph (Cell Diagram Forest)

universe j r k s v w

variable {T : Presentation.{j, r}} {U : Presentation.{k, s}} {Γ Δ Θ : Context T}

namespace Context

theorem forest_comp (f : Γ ⟶ Δ) (g : Δ ⟶ Θ) :
    Cell.forest (f ≫ g) = fun i => (g.forest i).substitute f.forest :=
  Cell.forest_seq f g

/-- The empty context is terminal because its unique incoming arrow has no output trees. -/
def emptyTerminal (T : Presentation.{j, r}) : Limits.IsTerminal (empty T) :=
  .ofUniqueHom (fun _ => Cell.ofDiagram (.wiring (.discard _)))
    (fun _ _ => Cell.ext (funext fun i => Fin.elim0 i))

end Context

namespace Derivation

variable {A : T.Judgment}

/-- The one-output hom-set is exactly the original proof type. -/
def arrowEquiv (Γ : Context T) (A : T.Judgment) :
    Derivation T Γ A ≃ (Γ ⟶ Context.singleton A) :=
  Equiv.trans
    (show Derivation T Γ A ≃ Forest Γ (Context.singleton A) from
      ⟨fun d _ => d, fun f => f 0, fun _ => rfl,
        fun f => funext fun i => by rw [Fin.eq_zero i]⟩)
    Cell.forestEquiv.symm

/-- Regard a derivation as a morphism into the singleton context of its conclusion. -/
abbrev arrow (d : Derivation T Γ A) : Γ ⟶ Context.singleton A := arrowEquiv Γ A d

@[simp] theorem forest_arrow (d : Derivation T Γ A) :
    Cell.forest d.arrow = fun _ => d := Cell.forest_ofForest _

theorem arrow_ofDiagram (d : Derivation T Γ A) :
    d.arrow = Cell.ofDiagram (Diagram.ofDerivation d) := by
  apply Cell.ext
  funext i
  rw [forest_arrow, Cell.forest_ofDiagram, Diagram.toForest_ofDerivation]

theorem arrow_substitute (d : Derivation T Γ A) (f : Δ ⟶ Γ) :
    (d.substitute f.forest).arrow = f ≫ d.arrow := by
  apply Cell.ext
  rw [Context.forest_comp, forest_arrow, forest_arrow]

/-- A primitive rule as a map out of its own list of premises. -/
def generator (T : Presentation.{j, r}) (r : T.Rule) :
    T.ruleContext r ⟶ Context.singleton (T.conclusion r) := Cell.ofDiagram (.generator r)

theorem arrow_apply (r : T.Rule) (children : Γ ⟶ T.ruleContext r) :
    (apply (T := T) (Γ := Γ) r children.forest).arrow = children ≫ generator T r := by
  apply Cell.ext
  rw [Context.forest_comp, forest_arrow]
  rfl

/-- Evaluate the generator on the forest of premises, avoiding the cost of
constructing a diagram and immediately normalizing it. -/
def cutRule (r : T.Rule) (children : Forest Γ (T.ruleContext r)) :
    Derivation T Γ (T.conclusion r) :=
  ((generator T r).forest 0).substitute children

theorem cutRule_eq (r : T.Rule) (children : Forest Γ (T.ruleContext r)) :
    cutRule r children = apply (T := T) (Γ := Γ) r children := rfl

theorem cutRule_arrow (r : T.Rule) (children : Forest Γ (T.ruleContext r)) :
    (cutRule r children).arrow =
      (show Γ ⟶ T.ruleContext r from Cell.ofForest children) ≫ generator T r := by
  rw [← arrow_apply, Cell.forest_ofForest, cutRule_eq]

end Derivation

namespace Model

/-- A choice of a model value for each position in the context. -/
abbrev Env (M : Model.{j, r, v} T) (Γ : Context T) := Polygraph.Environment M Γ

/-- Evaluate all output derivations of a forest in the same input environment. -/
def evalForest (M : Model.{j, r, v} T) (f : Forest Γ Δ) (e : M.Env Γ) : M.Env Δ :=
  fun i => (f i).eval M e

/-- PLift accommodates models returning proofs of propositions as well as data. -/
def semantics (M : Model.{j, r, v} T) : Context T ⥤ Type v where
  obj Γ := PLift (M.Env Γ)
  map f := ↾fun e => ⟨M.evalForest f.forest e.down⟩
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro e
    exact congrArg PLift.up (Cell.eval_seq M f g e.down)

theorem map_diagram (M : Model.{j, r, v} T) (d : Diagram T Γ Δ) (e : M.Env Γ) :
    (M.semantics.map (Cell.ofDiagram d) (PLift.up e)).down = d.eval M e :=
  Cell.eval_ofDiagram M d e

/-- All type-valued models of a fixed size form a category. -/
instance category (T : Presentation.{j, r}) : Category (Model.{j, r, v + 1} T) where
  Hom M N := M.Hom N
  id M := ⟨fun _ x => x, fun _ _ => rfl⟩
  comp f g := ⟨fun A x => g.map A (f.map A x), by
    intro r xs
    rw [f.preserves, g.preserves]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The model of closed derivations is initial among models of the presentation. -/
def termInitial (T : Presentation.{j, r}) :
    Limits.IsInitial (termModel T (Context.empty T)) :=
  .ofUniqueHom (fun M => interpretation M (fun i => Fin.elim0 i))
    (fun M f => interpretation_unique M _ f (fun i => Fin.elim0 i))

/-- Interpret a model homomorphism as a natural transformation on context semantics. -/
def Hom.naturality {M N : Model.{j, r, v} T} (f : M.Hom N) :
    M.semantics ⟶ N.semantics where
  app _ := ↾fun e => ⟨fun i => f.map _ (e.down i)⟩
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro e
    exact congrArg PLift.up (funext fun i => eval_hom f e.down (d.forest i))

end Model

namespace Derivation

/-- Evaluate the one-component forest directly. The equation below identifies
this executable operation with mapping the corresponding quotient cell. -/
def denote {A} (d : Derivation T Γ A) (M : Model.{j, r, v} T) (e : M.Env Γ) : M.Carrier A :=
  M.evalForest (Δ := Context.singleton A) (fun _ => d) e 0

theorem denote_eq_eval {A} (d : Derivation T Γ A) (M : Model.{j, r, v} T) (e : M.Env Γ) :
    d.denote M e = d.eval M e := rfl

theorem denote_eq_map {A} (d : Derivation T Γ A) (M : Model.{j, r, v} T) (e : M.Env Γ) :
    d.denote M e = (M.semantics.map d.arrow (PLift.up e)).down 0 := by
  change _ = M.evalForest d.arrow.forest e 0
  rw [forest_arrow]
  rfl

theorem denote_substitute {A} (d : Derivation T Γ A) (f : Δ ⟶ Γ)
    (M : Model.{j, r, v} T) (e : M.Env Δ) :
    (d.substitute f.forest).denote M e = d.denote M (M.semantics.map f (PLift.up e)).down := by
  rw [denote_eq_map, arrow_substitute, Functor.map_comp, d.denote_eq_map]
  rfl

end Derivation

instance Presentation.category : Category (Presentation.{j, r}) where
  Hom := Translation
  id := Translation.identity
  comp := Translation.comp
  id_comp := Translation.identity_comp
  comp_id := Translation.comp_identity
  assoc := Translation.comp_assoc

namespace Translation

/-- Rule expansion on cells agrees with the explicit polygraph translation. -/
def contexts (f : Translation T U) : Context T ⥤ Context U where
  obj Γ := Γ.map f.judgment
  map g := Cell.ofForest (fun i => f.translate (g.forest i))
  map_id Γ := by
    apply Cell.ext
    rw [Cell.forest_ofForest]
    rfl
  map_comp g h := by
    apply Cell.ext
    simp only [Context.forest_comp, Cell.forest_ofForest]
    exact funext fun i => f.translate_substitute (h.forest i) g.forest

theorem map_diagram (f : Translation T U) (d : Diagram T Γ Δ) :
    f.contexts.map (Cell.ofDiagram d) = Cell.ofDiagram (Polygraph.Translation.diagram f d) := rfl

theorem map_arrow (f : Translation T U) {A} (d : Derivation T Γ A) :
    f.contexts.map d.arrow = (f.translate d).arrow := by
  apply Cell.ext
  change Cell.forest (Cell.ofForest (T := U) (Γ := Γ.map f.judgment)
    (Δ := Context.singleton (f.judgment A)) (fun i => f.translate (d.arrow.forest i))) = _
  rw [Cell.forest_ofForest, Derivation.forest_arrow]
  exact (Derivation.forest_arrow (f.translate d)).symm

theorem semantics_square (f : Translation T U) (M : Model.{k, s, v} U)
    (d : Γ ⟶ Δ) (e : (f.pullback M).Env Γ) :
    M.semantics.map (f.contexts.map d) (PLift.up e) =
      (f.pullback M).semantics.map d (PLift.up e) := by
  apply congrArg PLift.up
  funext i
  change ((Cell.ofForest (T := U) (Γ := Γ.map f.judgment) (Δ := Δ.map f.judgment)
    (fun i => f.translate (d.forest i))).forest i).eval M e = _
  rw [Cell.forest_ofForest]
  exact f.eval_translate M e (d.forest i)

end Translation
end Foundation.Logic
