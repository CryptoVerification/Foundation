module

public import Foundation.Probability.Category
public import Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic
public import Mathlib.CategoryTheory.MarkovCategory.Basic

/-!
# Independent products and copying in the Markov category

The symmetric tensor draws independently. Copying, by contrast, duplicates an already sampled
value. These operations make the PMF Kleisli category a Markov category in the sense of Mathlib.
-/

@[expose] public section

namespace Foundation.Probability.Stoch

open CategoryTheory MonoidalCategory ComonObj

noncomputable section
universe u

/-- Data for the independent tensor. -/
instance tensorData : MonoidalCategoryStruct Stoch.{u} where
  tensorObj X Y := of (carrier X × carrier Y)
  whiskerLeft _ {_ _} f := Kernel.tensor (Kernel.det id) f
  whiskerRight {_ _} f _ := Kernel.tensor f (Kernel.det id)
  tensorHom {_ _ _ _} f g := Kernel.tensor f g
  tensorUnit := of PUnit.{u + 1}
  associator X Y Z := iso (Equiv.prodAssoc (carrier X) (carrier Y) (carrier Z))
  leftUnitor X := iso (Equiv.punitProd (carrier X))
  rightUnitor X := iso (Equiv.prodPUnit (carrier X))

private theorem tensor_apply {W X Y Z : Stoch.{u}} (f : W ⟶ X) (g : Y ⟶ Z)
    (a : carrier (W ⊗ Y)) :
    (f ⊗ₘ g) a = (f a.1).bind fun x => (g a.2).map (Prod.mk x) := rfl

private theorem comp_apply {X Y Z : Stoch.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : carrier X) :
    (f ≫ g) x = (f x).bind g := rfl

private theorem id_apply {X : Stoch.{u}} (x : carrier X) : (𝟙 X) x = PMF.pure x := rfl

private theorem assoc_apply {X Y Z : Stoch.{u}} (a : carrier ((X ⊗ Y) ⊗ Z)) :
    (α_ X Y Z).hom a = PMF.pure (a.1.1, a.1.2, a.2) := rfl

private theorem assoc_inv_apply {X Y Z : Stoch.{u}} (a : carrier (X ⊗ (Y ⊗ Z))) :
    (α_ X Y Z).inv a = PMF.pure ((a.1, a.2.1), a.2.2) := rfl

private theorem left_apply {X : Stoch.{u}} (a : carrier (𝟙_ _ ⊗ X)) :
    (λ_ X).hom a = PMF.pure a.2 := rfl

private theorem right_apply {X : Stoch.{u}} (a : carrier (X ⊗ 𝟙_ _)) :
    (ρ_ X).hom a = PMF.pure a.1 := rfl

instance monoidal : MonoidalCategory Stoch.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by
      intros
      funext x
      simp only [tensor_apply, id_apply, PMF.pure_bind, PMF.pure_map]
      rfl)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := fun f g h k => Kernel.tensor_seq f g h k)
    (associator_naturality := by
      intros X₁ X₂ X₃ Y₁ Y₂ Y₃ f g h
      funext x
      simp only [comp_apply, tensor_apply, assoc_apply, PMF.pure_bind, PMF.bind_bind,
        PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.map_comp]
      rfl)
    (leftUnitor_naturality := by
      intros
      funext x
      simp only [comp_apply, tensor_apply, id_apply, left_apply, PMF.pure_bind,
        PMF.bind_map, Function.comp_def]
      exact PMF.bind_pure _)
    (rightUnitor_naturality := by
      intros
      funext x
      simp only [comp_apply, tensor_apply, id_apply, right_apply, PMF.pure_bind,
        PMF.pure_map, PMF.bind_bind]
      exact PMF.bind_pure _)
    (pentagon := by
      intros
      funext x
      simp only [comp_apply, tensor_apply, assoc_apply, id_apply, PMF.pure_bind, PMF.pure_map])
    (triangle := by
      intros
      funext x
      simp only [comp_apply, tensor_apply, assoc_apply, left_apply, right_apply, id_apply,
        PMF.pure_bind, PMF.pure_map])

private theorem whiskerL (X : Stoch.{u}) {Y Z : Stoch.{u}} (f : Y ⟶ Z) :
    X ◁ f = 𝟙 X ⊗ₘ f := rfl

private theorem whiskerR {X Y : Stoch.{u}} (f : X ⟶ Y) (Z : Stoch.{u}) :
    f ▷ Z = f ⊗ₘ 𝟙 Z := rfl

/-- The deterministic isomorphism that exchanges the two outputs of a tensor product. -/
def swapIso (X Y : Stoch.{u}) : X ⊗ Y ≅ Y ⊗ X :=
  iso (Equiv.prodComm (carrier X) (carrier Y))

theorem swapIso_apply {X Y : Stoch.{u}} (a : carrier (X ⊗ Y)) :
    (swapIso X Y).hom a = PMF.pure (a.2, a.1) := rfl

instance braided : BraidedCategory Stoch.{u} where
  braiding := swapIso
  braiding_naturality_right := by
    intros
    funext x
    simp only [whiskerL, whiskerR, comp_apply, tensor_apply, id_apply, swapIso_apply,
      PMF.pure_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
  braiding_naturality_left := by
    intros
    funext x
    simp only [whiskerL, whiskerR, comp_apply, tensor_apply, id_apply, swapIso_apply,
      PMF.pure_bind, PMF.pure_map, PMF.bind_bind]
    rfl
  hexagon_forward := by
    intros
    funext x
    simp only [whiskerL, whiskerR, comp_apply, tensor_apply, id_apply, swapIso_apply,
      assoc_apply, PMF.pure_bind, PMF.pure_map]
  hexagon_reverse := by
    intros
    funext x
    simp only [whiskerL, whiskerR, comp_apply, tensor_apply, id_apply, swapIso_apply,
      assoc_inv_apply, PMF.pure_bind, PMF.pure_map]

private theorem braiding_apply {X Y : Stoch.{u}} (a : carrier (X ⊗ Y)) :
    (β_ X Y).hom a = PMF.pure (a.2, a.1) := rfl

instance symmetric : SymmetricCategory Stoch.{u} where
  symmetry := by
    intros
    funext x
    simp only [comp_apply, braiding_apply, PMF.pure_bind, id_apply]
    rfl

/-- Discard and diagonal are pure functions. -/
instance comonoid (X : Stoch.{u}) : ComonObj X where
  counit := fun _ => PMF.pure PUnit.unit
  comul := fun x => PMF.pure (x, x)
  counit_comul := by
    funext x
    simp only [whiskerR, comp_apply, tensor_apply, id_apply, PMF.pure_bind, PMF.pure_map]
    rfl
  comul_counit := by
    funext x
    simp only [whiskerL, comp_apply, tensor_apply, id_apply, PMF.pure_bind, PMF.pure_map]
    rfl
  comul_assoc := by
    funext x
    simp only [whiskerL, whiskerR, comp_apply, tensor_apply, id_apply, assoc_apply,
      PMF.pure_bind, PMF.pure_map]

theorem copy_apply {X : Stoch.{u}} (x : carrier X) :
    Δ[X] x = PMF.pure (x, x) := rfl

theorem discard_apply {X : Stoch.{u}} (x : carrier X) :
    ε[X] x = PMF.pure PUnit.unit := rfl

instance commutative (X : Stoch.{u}) : IsCommComonObj X where
  comul_comm := by
    funext x
    simp only [comp_apply, copy_apply, braiding_apply, PMF.pure_bind]

instance copyDiscard : CopyDiscardCategory Stoch.{u} where
  copy_tensor := by
    intros
    funext x
    simp only [tensorμ, whiskerL, whiskerR, comp_apply, tensor_apply, id_apply,
      assoc_apply, assoc_inv_apply, braiding_apply, copy_apply, PMF.pure_bind, PMF.pure_map]
    rfl
  discard_tensor := by
    intros
    funext x
    simp only [comp_apply, tensor_apply, left_apply, discard_apply, PMF.pure_bind, PMF.pure_map]
  copy_unit := rfl
  discard_unit := rfl

instance markov : MarkovCategory Stoch.{u} where
  discard_natural f := funext fun x => PMF.bind_const (f x) (PMF.pure PUnit.unit)

/-- Copying an intermediate value and applying a kernel to one copy forms its joint law. -/
theorem copy_comp_apply {X Y Z : Stoch.{u}} (p : X ⟶ Y) (f : Y ⟶ Z) (x : carrier X) :
    (p ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ f)) x = Kernel.joint (p x) f := by
  apply congrArg (PMF.bind (p x))
  funext y
  simp only [comp_apply, copy_apply, tensor_apply, id_apply, PMF.pure_bind]

/-- Keeping the intermediate value makes equality of composites equivalent to agreement
on every intermediate state that can occur. -/
theorem copy_comp_eq_iff {X Y Z : Stoch.{u}} (p : X ⟶ Y) (f g : Y ⟶ Z) :
    p ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ f) = p ≫ Δ[Y] ≫ (𝟙 Y ⊗ₘ g) ↔
      ∀ x y, y ∈ (p x).support → f y = g y := by
  constructor
  · intro same x
    apply (Kernel.joint_eq_iff (p x) f g).mp
    simpa only [copy_comp_apply] using congrFun same x
  · intro same
    funext x
    rw [copy_comp_apply, copy_comp_apply]
    exact (Kernel.joint_eq_iff (p x) f g).mpr (same x)

theorem det_deterministic {X Y : Stoch.{u}} (g : carrier X → carrier Y) :
    Deterministic (X := X) (Y := Y) (Kernel.det g) where
  hom_counit := MarkovCategory.discard_natural _
  hom_comul := by
    funext x
    simp only [comp_apply, copy_apply, tensor_apply, Kernel.det, PMF.pure_bind, PMF.pure_map]

/-- Diagonal preservation forces all possible results on the same input
to be equal. For PMFs this uses the support of the independent tensor. -/
theorem unique_output {X Y : Stoch.{u}} (f : X ⟶ Y) [Deterministic f] (x : carrier X)
    {a b : carrier Y} (ha : a ∈ (f x).support) (hb : b ∈ (f x).support) : a = b := by
  have h : (a, b) ∈ ((Δ[X] ≫ (f ⊗ₘ f)) x).support := by
    simp only [comp_apply, copy_apply, PMF.pure_bind, tensor_apply]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨a, ha,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨b, hb, rfl⟩⟩
  rw [← Deterministic.copy_natural f] at h
  obtain ⟨y, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  rw [copy_apply, PMF.mem_support_pure_iff] at h
  exact (congrArg Prod.fst h).trans (congrArg Prod.snd h).symm

/-- In this model the deterministic subcategory consists exactly of functions. -/
theorem deterministic_iff {X Y : Stoch.{u}} (f : X ⟶ Y) :
    Deterministic f ↔ ∃ g : carrier X → carrier Y, f = Kernel.det g := by
  constructor
  · intro h
    choose g hg using fun x => (f x).support_nonempty
    refine ⟨g, funext fun x => PMF.ext fun y => ?_⟩
    have hs : (f x).support = {g x} := by
      ext z
      exact ⟨fun hz => unique_output f x hz (hg x), fun eq => (show z = g x from eq).symm ▸ hg x⟩
    by_cases hy : y = g x
    · subst y
      exact ((f x).apply_eq_one_iff _ |>.mpr hs).trans (PMF.pure_apply_self _).symm
    · exact ((f x).apply_eq_zero_iff y |>.mpr (by rw [hs]; exact hy)).trans
        (PMF.pure_apply_of_ne _ _ hy).symm
  · rintro ⟨g, rfl⟩
    exact det_deterministic g

/-- Interchange of two independent draws follows from naturality of the
symmetry. A continuation may use both results, in their original order. -/
theorem exchange {X Y Z : Type u} (p : PMF X) (q : PMF Y) (k : X → Y → PMF Z) :
    (p.bind fun x => q.bind (k x)) = q.bind (fun y => p.bind fun x => k x y) := by
  have h := congrFun (BraidedCategory.braiding_naturality (stateEquiv X p) (stateEquiv Y q))
    (PUnit.unit, PUnit.unit)
  simp only [comp_apply, tensor_apply, braiding_apply, PMF.pure_bind] at h
  have h' := congrArg (fun law : PMF (Y × X) => law.bind fun pair => k pair.2 pair.1) h
  change (((p.bind fun x => q.map (Prod.mk x)).map Prod.swap).bind
    (fun pair => k pair.2 pair.1)) =
      (q.bind fun y => p.map (Prod.mk y)).bind (fun pair => k pair.2 pair.1) at h'
  simpa only [PMF.bind_map, PMF.bind_bind, Function.comp_def, Prod.swap_prod_mk] using h'

end
end Foundation.Probability.Stoch
