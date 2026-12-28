module

public import Foundation.Logic.Cartesian
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Equivalence of models and product-preserving functors

Type-valued models of a finite-arity rule presentation are equivalent to
finite-product-preserving functors out of its polygraphic context category. In particular every
natural transformation is determined by its action on single judgments.
-/

@[expose] public section

namespace Foundation.Logic
open CategoryTheory CategoryTheory.Limits
open Polygraph (Cell)
universe j r v

variable {T : Presentation.{j, r}} {Γ Δ : Context T}

/-- All finite-product-preserving interpretations at a fixed output universe. -/
abbrev ProductModels (T : Presentation.{j, r}) : ObjectProperty (Context T ⥤ Type v) :=
  fun F => PreservesFiniteProducts F

namespace Model

variable {M N : Model.{j, r, v + 1} T}

/-- The same evaluation as `semantics` without the lift needed for Prop.
This keeps the target universe of the functor equal to that of the data. -/
def values (M : Model.{j, r, v + 1} T) : Context T ⥤ Type v where
  obj Γ := M.Env Γ
  map f := ↾Cell.eval M f
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Cell.eval_seq M f g x

theorem values_semantics (M : Model.{j, r, v + 1} T) (d : Γ ⟶ Δ) (e : M.Env Γ) :
    M.semantics.map d (PLift.up e) = PLift.up (M.values.map d e) := rfl

instance values_preserves (M : Model.{j, r, v + 1} T) :
    PreservesFiniteProducts M.values := by
  apply Context.preservesProducts
  · refine IsTerminal.ofUniqueHom (fun _ => ↾fun _ i => Fin.elim0 i) ?_
    intro X f
    apply ConcreteCategory.hom_ext
    intro x
    exact funext fun i => Fin.elim0 i
  · intro A B
    refine BinaryFan.isLimitMk (fun s => ↾fun x => M.join (s.fst x) (s.snd x)) ?_ ?_ ?_
    · intro s
      apply ConcreteCategory.hom_ext
      intro x
      exact M.join_fst (s.fst x) (s.snd x)
    · intro s
      apply ConcreteCategory.hom_ext
      intro x
      exact M.join_snd (s.fst x) (s.snd x)
    · intro s m h k
      apply ConcreteCategory.hom_ext
      intro x
      rw [← h, ← k]
      exact (M.join_eta (m x)).symm

/-- Act on the values of an environment by the model homomorphism at each judgment. -/
def Hom.components (f : M.Hom N) : M.values ⟶ N.values where
  app _ := ↾fun e i => f.map _ (e i)
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro e
    exact funext fun i => eval_hom f e (d.forest i)

/-- Recover the map on one carrier by evaluating the natural transformation on a singleton. -/
def atJudgment (η : M.values ⟶ N.values) (A : T.Judgment) (x : M.Carrier A) : N.Carrier A :=
  η.app (Context.singleton A) (fun _ => x) 0

theorem atPosition (η : M.values ⟶ N.values) (e : M.Env Γ) (i : Fin Γ.length) :
    atJudgment η (Γ.claim i) (e i) = η.app Γ e i :=
  congrFun (ConcreteCategory.congr_hom (η.naturality (Cell.projection Γ i)) e) 0

/-- Recover a model homomorphism from a natural transformation of environment functors. -/
def ofNatTrans (η : M.values ⟶ N.values) : M.Hom N where
  map := atJudgment η
  preserves r e := by
    have h := congrFun (ConcreteCategory.congr_hom (η.naturality (Derivation.generator T r)) e) 0
    exact h.trans (congrArg (N.operation r)
      (funext fun i => (atPosition (Γ := T.ruleContext r) η e i).symm))

/-- Model homomorphisms correspond exactly to natural transformations on environments. -/
def homEquiv (M N : Model.{j, r, v + 1} T) : M.Hom N ≃ (M.values ⟶ N.values) where
  toFun := Hom.components
  invFun := ofNatTrans
  left_inv _ := rfl
  right_inv η := by
    apply NatTrans.ext
    funext Γ
    apply ConcreteCategory.hom_ext
    intro e
    exact funext fun i => atPosition (Γ := Γ) η e i

/-- Interpret models as functors preserving the chosen products of contexts. -/
def toProducts (T : Presentation.{j, r}) :
    Model.{j, r, v + 1} T ⥤ (ProductModels.{j, r, v} T).FullSubcategory where
  obj M := ⟨M.values, M.values_preserves⟩
  map f := ObjectProperty.homMk f.components
  map_id _ := rfl
  map_comp _ _ := rfl

instance toProducts_faithful (T : Presentation.{j, r}) : (toProducts.{j, r, v} T).Faithful where
  map_injective {M N} _ _ h := (homEquiv M N).injective (congrArg (fun e => e.hom) h)

instance toProducts_full (T : Presentation.{j, r}) : (toProducts.{j, r, v} T).Full where
  map_surjective {M N} η := ⟨ofNatTrans η.hom, by
    apply ObjectProperty.hom_ext
    exact (homEquiv M N).apply_symm_apply η.hom⟩

end Model

namespace ProductModels
noncomputable section
variable (F : Context T ⥤ Type v) [PreservesFiniteProducts F]

/-- The coordinate map is an isomorphism because both cones are limiting. -/
def split (Γ : Context T) :
    F.obj Γ ≅ (∀ i, F.obj (Context.singleton (Γ.claim i))) :=
  IsLimit.conePointUniqueUpToIso
    ((Fan.isLimitMapConeEquiv F _ Γ.coordinates) (isLimitOfPreserves F Γ.coordinatesLimit))
    (Types.productLimitCone.{0, v} (fun i => F.obj (Context.singleton (Γ.claim i)))).isLimit

theorem split_apply (Γ : Context T) (x : F.obj Γ) (i : Fin Γ.length) :
    (split F Γ).hom x i = F.map (Cell.projection Γ i) x := rfl

/-- Evaluate each generating rule after assembling its tuple of input values. -/
def model : Model.{j, r, v + 1} T where
  Carrier A := F.obj (Context.singleton A)
  operation r e := F.map (Derivation.generator T r) ((split F (T.ruleContext r)).inv e)

private theorem project (f : Γ ⟶ Δ) (i : Fin Δ.length) :
    f ≫ Cell.projection Δ i = (f.forest i).arrow := by
  apply Cell.ext
  rw [Context.forest_comp, Derivation.forest_arrow]
  rfl

theorem split_map (f : Γ ⟶ Δ) (x : F.obj Γ) (i : Fin Δ.length) :
    (split F Δ).hom (F.map f x) i = F.map (f.forest i).arrow x := by
  rw [split_apply, ← project]
  exact (ConcreteCategory.congr_hom (F.map_comp f (Cell.projection Δ i)) x).symm

/-- Reconstructing the rule operations recovers the value on every proof,
including rules with no premises. -/
theorem eval {A} (d : Derivation T Γ A) (x : F.obj Γ) :
    d.eval (model F) ((split F Γ).hom x) = F.map d.arrow x := by
  induction d with
  | hypothesis i =>
    have hp : (Derivation.hypothesis (Γ := Γ) i).arrow = Cell.projection Γ i := by
      apply Cell.ext
      rw [Derivation.forest_arrow]
      rfl
    rw [hp]
    exact split_apply F Γ x i
  | apply r children ih =>
    let f : Γ ⟶ T.ruleContext r := Cell.ofForest children
    have assembled :
        (fun i => (children i).eval (model F) ((split F Γ).hom x)) =
        (split F (T.ruleContext r)).hom (F.map f x) := by
      funext i
      rw [ih, split_map]
      simp only [f, Cell.forest_ofForest]
      rfl
    have back : (split F (T.ruleContext r)).inv
        ((split F (T.ruleContext r)).hom (F.map f x)) = F.map f x :=
      ConcreteCategory.congr_hom (split F (T.ruleContext r)).hom_inv_id _
    change F.map (Derivation.generator T r)
      ((split F (T.ruleContext r)).inv (fun i =>
        (children i).eval (model F) ((split F Γ).hom x))) =
      F.map (Derivation.cutRule (Γ := Γ) r children).arrow x
    rw [assembled, back, Derivation.cutRule_arrow]
    exact (ConcreteCategory.congr_hom (F.map_comp f (Derivation.generator T r)) x).symm

/-- Recover the original functor up to natural isomorphism from its model on singletons. -/
def reconstruction : F ≅ (model F).values :=
  NatIso.ofComponents (split F) (by
    intro Γ Δ f
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact (split_map F f x i).trans (eval F (f.forest i) x).symm)

end
end ProductModels

namespace Model

/-- A proposition-valued security model fits the data-valued equivalence
by lifting each individual judgment. -/
def lifted (M : Model.{j, r, v} T) : Model.{j, r, v + 1} T where
  Carrier A := PLift (M.Carrier A)
  operation r e := PLift.up (M.operation r fun i => (e i).down)

theorem eval_lifted (M : Model.{j, r, v} T) {A} (d : Derivation T Γ A) (e : M.Env Γ) :
    d.eval M.lifted (fun i => PLift.up (e i)) = PLift.up (d.eval M e) := by
  induction d with
  | hypothesis => rfl
  | apply r children ih =>
    change PLift.up (M.operation r fun i =>
      ((children i).eval M.lifted (fun k => PLift.up (e k))).down) = _
    simp only [ih]
    rfl

/-- Lifting the whole environment or lifting each component gives
naturally isomorphic semantics, including for empty contexts. -/
def liftedIso (M : Model.{j, r, v} T) : M.semantics ≅ M.lifted.values :=
  NatIso.ofComponents (fun Γ => {
    hom := ↾fun e i => PLift.up (e.down i)
    inv := ↾fun e => PLift.up fun i => (e i).down
    hom_inv_id := rfl
    inv_hom_id := rfl }) (by
      intro Γ Δ f
      apply ConcreteCategory.hom_ext
      intro e
      exact funext fun i => (M.eval_lifted (f.forest i) e.down).symm)

instance toProducts_essSurj (T : Presentation.{j, r}) :
    (toProducts.{j, r, v} T).EssSurj where
  mem_essImage F := by
    let : PreservesFiniteProducts F.obj := F.property
    refine ⟨ProductModels.model F.obj, ⟨?_⟩⟩
    exact ObjectProperty.isoMk (ProductModels T) (ProductModels.reconstruction F.obj).symm

instance (T : Presentation.{j, r}) : (toProducts.{j, r, v} T).IsEquivalence where

/-- The equivalence is for type-valued models of the given presentation.
No semantic completeness of a particular cryptographic theory is assumed. -/
noncomputable def productEquivalence (T : Presentation.{j, r}) :
    Model.{j, r, v + 1} T ≌ (ProductModels.{j, r, v} T).FullSubcategory :=
  (toProducts T).asEquivalence

end Model
end Foundation.Logic
