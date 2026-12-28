module

public import Foundation.Crypto.Logic.Polygraph.GameCategory
public import Foundation.Crypto.Logic.Polygraph.GameCoherenceProduct

/-!
# The independent tensor of games

Independent game products descend to a symmetric monoidal category.
The tensor acts on the two sampled registers separately and charges both
losses. Its structural isomorphisms are zero-loss changes of coordinates.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.Experiment.GameCoherence

open Foundation.Probability CategoryTheory MonoidalCategory
open scoped ENNReal

universe u
noncomputable section

variable {W X Y Z : Observed.{u}}

def Arrow.tensor (f : W ⟶ X) (g : Y ⟶ Z) : product W Y ⟶ product X Z where
  kernel := Kernel.tensor f.kernel g.kernel
  loss := f.loss + g.loss
  realized := by
    obtain ⟨p, hp, lp⟩ := f.realized
    obtain ⟨q, hq, lq⟩ := g.realized
    refine ⟨p.parallel q, ?_, ?_⟩
    · exact (funext (p.parallel_kernel q)).trans (congrArg₂ Kernel.tensor hp hq)
    · exact (p.parallel_loss q).trans (congrArg₂ (· + ·) lp lq)

def unit : Observed.{u} := ⟨PUnit, .pure PUnit.unit, fun _ => True⟩

/-- An equivalence preserving the law and the event gives an isomorphism with zero loss. -/
def isoOfEquiv (X Y : Observed.{u}) (e : X.Outcome ≃ Y.Outcome)
    (preserve : X.program.eval.map e = Y.program.eval)
    (agree : ∀ x, X.event x ↔ Y.event (e x)) : X ≅ Y where
  hom := (Path.step (.ofMap X Y e preserve (fun x _ => agree x))).arrow
  inv := (Path.step (.ofMap Y X e.symm (by
    rw [← preserve, PMF.map_comp]
    simpa only [Equiv.symm_comp_self] using PMF.map_id X.program.eval)
    (by intro y _; simpa using (agree (e.symm y)).symm))).arrow
  hom_inv_id := by
    refine Arrow.ext ?_ (zero_add 0)
    funext x
    change (PMF.pure (e x)).bind (Kernel.det e.symm) = PMF.pure x
    rw [PMF.pure_bind, Kernel.det, e.symm_apply_apply]
  inv_hom_id := by
    refine Arrow.ext ?_ (zero_add 0)
    funext y
    change (PMF.pure (e.symm y)).bind (Kernel.det e) = PMF.pure y
    rw [PMF.pure_bind, Kernel.det, e.apply_symm_apply]

private theorem assoc_law (X Y Z : Observed.{u}) :
    (product (product X Y) Z).program.eval.map (Equiv.prodAssoc _ _ _) =
      (product X (product Y Z)).program.eval := by
  simp only [product, Program.eval, eval_map, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
    PMF.map_comp, Function.comp_def]
  rfl

instance tensorData : MonoidalCategoryStruct Observed.{u} where
  tensorObj := product
  tensorHom := Arrow.tensor
  whiskerLeft X {_} {_} f := Arrow.tensor (𝟙 X) f
  whiskerRight {_} {_} f X := Arrow.tensor f (𝟙 X)
  tensorUnit := unit
  associator X Y Z := isoOfEquiv _ _ (Equiv.prodAssoc X.Outcome Y.Outcome Z.Outcome)
    (by exact assoc_law X Y Z) (fun _ => and_assoc)
  leftUnitor X := isoOfEquiv _ _ (Equiv.punitProd X.Outcome) (product_right unit X)
    (fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩)
  rightUnitor X := isoOfEquiv _ _ (Equiv.prodPUnit X.Outcome) (product_left X unit)
    (fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩)

theorem loss_tensor (f : W ⟶ X) (g : Y ⟶ Z) : (f ⊗ₘ g).loss = f.loss + g.loss := rfl

theorem parallel_arrow (p : Path W X) (q : Path Y Z) :
    (p.parallel q).arrow = p.arrow ⊗ₘ q.arrow :=
  Arrow.ext (funext (p.parallel_kernel q)) (p.parallel_loss q)

theorem kernel_tensor (f : W ⟶ X) (g : Y ⟶ Z) :
    kernels.map (f ⊗ₘ g) = kernels.map f ⊗ₘ kernels.map g := rfl

theorem loss_identity (X : Observed.{u}) : Arrow.loss (X := X) (Y := X) (𝟙 X) = 0 := rfl

private theorem whiskerL_loss (X : Observed.{u}) (f : Y ⟶ Z) :
    (X ◁ f).loss = f.loss := zero_add f.loss

private theorem whiskerR_loss (f : Y ⟶ Z) (X : Observed.{u}) :
    (f ▷ X).loss = f.loss := add_zero f.loss

private theorem associator_loss (X Y Z : Observed.{u}) : (α_ X Y Z).hom.loss = 0 := rfl
private theorem associator_inv_loss (X Y Z : Observed.{u}) : (α_ X Y Z).inv.loss = 0 := rfl
private theorem left_loss (X : Observed.{u}) : (λ_ X).hom.loss = 0 := rfl
private theorem right_loss (X : Observed.{u}) : (ρ_ X).hom.loss = 0 := rfl

instance monoidal : MonoidalCategory Observed.{u} :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => ext_map (id_tensorHom_id (kernels.obj X) (kernels.obj Y))
      (zero_add 0))
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := fun f g h k =>
      ext_map (tensorHom_comp_tensorHom (kernels.map f) (kernels.map g)
        (kernels.map h) (kernels.map k))
        (add_add_add_comm f.loss g.loss h.loss k.loss))
    (associator_naturality := fun f g h => by
      refine ext_map (associator_naturality (kernels.map f) (kernels.map g) (kernels.map h)) ?_
      simp only [loss_comp, loss_tensor, associator_loss, zero_add, add_zero, add_assoc])
    (leftUnitor_naturality := fun f => by
      refine ext_map (leftUnitor_naturality (kernels.map f)) ?_
      simp only [loss_comp, loss_tensor, loss_identity, left_loss, zero_add, add_zero])
    (rightUnitor_naturality := fun f => by
      refine ext_map (rightUnitor_naturality (kernels.map f)) ?_
      simp only [loss_comp, loss_tensor, loss_identity, right_loss, zero_add, add_zero])
    (pentagon := fun W X Y Z => by
      refine ext_map (pentagon (kernels.obj W) (kernels.obj X) (kernels.obj Y) (kernels.obj Z)) ?_
      simp only [loss_comp, loss_tensor, loss_identity, associator_loss, zero_add])
    (triangle := fun X Y => by
      refine ext_map (triangle (kernels.obj X) (kernels.obj Y)) ?_
      simp only [loss_comp, loss_tensor, loss_identity, associator_loss, left_loss, right_loss,
        zero_add])

/-- Exchange two independent observations. -/
def swapIso (X Y : Observed.{u}) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfEquiv _ _ (Equiv.prodComm X.Outcome Y.Outcome) (product_swap X Y) (fun _ => and_comm)

theorem swapIso_hom_loss (X Y : Observed.{u}) : (swapIso X Y).hom.loss = 0 := rfl

instance braided : BraidedCategory Observed.{u} where
  braiding := swapIso
  braiding_naturality_right X {_} {_} f := by
    refine ext_map (BraidedCategory.braiding_naturality_right (kernels.obj X) (kernels.map f)) ?_
    simp only [loss_comp, whiskerL_loss, whiskerR_loss, swapIso_hom_loss, zero_add, add_zero]
  braiding_naturality_left {_} {_} f Z := by
    refine ext_map (BraidedCategory.braiding_naturality_left (kernels.map f) (kernels.obj Z)) ?_
    simp only [loss_comp, whiskerL_loss, whiskerR_loss, swapIso_hom_loss, zero_add, add_zero]
  hexagon_forward X Y Z := by
    refine ext_map (BraidedCategory.hexagon_forward (kernels.obj X)
      (kernels.obj Y) (kernels.obj Z)) ?_
    simp only [loss_comp, whiskerL_loss, whiskerR_loss, swapIso_hom_loss, associator_loss, zero_add]
  hexagon_reverse X Y Z := by
    refine ext_map (BraidedCategory.hexagon_reverse (kernels.obj X)
      (kernels.obj Y) (kernels.obj Z)) ?_
    simp only [loss_comp, whiskerL_loss, whiskerR_loss, swapIso_hom_loss,
      associator_inv_loss, zero_add]

instance symmetric : SymmetricCategory Observed.{u} where
  symmetry X Y := ext_map (SymmetricCategory.symmetry (kernels.obj X) (kernels.obj Y)) (zero_add 0)

/-- Forgetting the loss and the chosen evidence preserves the entire
symmetric monoidal structure, with identity comparison isomorphisms. -/
def kernelsCore : kernels.{u}.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left := by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  μIso_hom_natural_right := by
    intros
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  associativity := by
    intros
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]
    rfl
  left_unitality := by
    intros
    simp only [Iso.refl_hom]
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    rfl
  right_unitality := by
    intros
    simp only [Iso.refl_hom]
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    rfl

instance kernelsMonoidal : kernels.{u}.Monoidal := kernelsCore.toMonoidal

instance kernelsBraided : kernels.{u}.Braided where
  braided X Y := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    erw [Category.id_comp, Category.comp_id]
    rfl

end
end CryptoLogic.Polygraph.Experiment.GameCoherence
