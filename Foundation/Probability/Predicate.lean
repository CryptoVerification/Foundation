module

public import Foundation.Logic.Predicate
public import Foundation.Probability.Category
public import Mathlib.CategoryTheory.Category.RelCat

/-!
# Possible and almost sure outcomes

Reachability forgets probabilities but retains the entire support. The two modal predicate
transformers factor through this relation. Since the laws are discrete, they also detect
probability one and positive probability.
-/

@[expose] public section

open CategoryTheory

namespace Foundation.Probability

open Logic
open scoped ENNReal

universe u

namespace Kernel
variable {X Y Z : Type*}

/-- Universal and existential quantification over the reachable outputs. -/
def sure (f : Kernel X Y) (P : Pred Y) : Pred X := fun x => ∀ y ∈ (f x).support, P y

/-- The predicate holds for at least one output in the kernel's support. -/
def possible (f : Kernel X Y) (P : Pred Y) : Pred X := fun x => ∃ y ∈ (f x).support, P y

/-- Input-output pairs with the output in the support of the kernel at that input. -/
abbrev Reach (f : Kernel X Y) := {xy : X × Y // xy.2 ∈ (f xy.1).support}

/-- Pull along the output leg of the support span and quantify along its input. -/
theorem sure_eq_forall (f : Kernel X Y) (P : Pred Y) :
    sure f P = Pred.forallAlong (fun z : Reach f => z.val.1)
      (Pred.pull (fun z : Reach f => z.val.2) P) := by
  funext x
  apply propext
  constructor
  · rintro h ⟨⟨x, y⟩, hy⟩ rfl
    exact h y hy
  · exact fun h y hy => h ⟨(x, y), hy⟩ rfl

theorem possible_eq_exists (f : Kernel X Y) (P : Pred Y) :
    possible f P = Pred.existsAlong (fun z : Reach f => z.val.1)
      (Pred.pull (fun z : Reach f => z.val.2) P) := by
  funext x
  apply propext
  constructor
  · rintro ⟨y, hy, hp⟩
    exact ⟨⟨(x, y), hy⟩, rfl, hp⟩
  · rintro ⟨⟨⟨x, y⟩, hy⟩, rfl, hp⟩
    exact ⟨y, hy, hp⟩

theorem sure_det (f : X → Y) (P : Pred Y) : sure (det f) P = Pred.pull f P := by
  funext x
  change (∀ y ∈ (PMF.pure (f x)).support, P y) = P (f x)
  simp

theorem possible_det (f : X → Y) (P : Pred Y) : possible (det f) P = Pred.pull f P := by
  funext x
  change (∃ y ∈ (PMF.pure (f x)).support, P y) = P (f x)
  simp

theorem sure_seq (f : Kernel X Y) (g : Kernel Y Z) (P : Pred Z) :
    sure (seq f g) P = sure f (sure g P) := by
  funext x
  apply propext
  constructor
  · exact fun h y hy z hz => h z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩)
  · intro h z hz
    obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact h y hy z hz

theorem possible_seq (f : Kernel X Y) (g : Kernel Y Z) (P : Pred Z) :
    possible (seq f g) P = possible f (possible g P) := by
  funext x
  apply propext
  constructor
  · rintro ⟨z, hz, p⟩
    obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact ⟨y, hy, z, hz, p⟩
  · rintro ⟨y, hy, z, hz, p⟩
    exact ⟨z, (PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy, hz⟩, p⟩

theorem sure_bind (p : PMF X) (f : Kernel X Y) (P : Pred Y) :
    sure (state (p.bind f)) P () ↔ sure (state p) (sure f P) () :=
  Iff.of_eq (congrFun (sure_seq (state p) f P) ())

theorem sure_map (p : PMF X) (f : X → Y) (P : Pred Y) :
    sure (state (p.map f)) P () ↔ sure (state p) (Pred.pull f P) () := by
  rw [← sure_det]
  exact sure_bind p (det f) P

theorem sure_iff_test (f : Kernel X Y) (P : Pred Y) (x : X) :
    sure f P x ↔ test f P x = 1 :=
  ⟨fun h => ((f x).toOuterMeasure_apply_eq_one_iff {y | P y}).mpr (fun y hy => h y hy),
   fun h _ hy => ((f x).toOuterMeasure_apply_eq_one_iff {y | P y}).mp h hy⟩

theorem possible_iff_test (f : Kernel X Y) (P : Pred Y) (x : X) :
    possible f P x ↔ 0 < test f P x := by
  exact Set.not_disjoint_iff.symm.trans <|
    (not_congr ((f x).toOuterMeasure_apply_eq_zero_iff {y | P y})).symm.trans pos_iff_ne_zero.symm

end Kernel

namespace Stoch

/-- A stochastic map has a total, countably branching reachability relation. -/
def support : Stoch.{u} ⥤ RelCat.{u} where
  obj := carrier
  map f := .ofRel {xy | xy.2 ∈ (f xy.1).support}
  map_id _ := by
    apply RelCat.Hom.ext
    ext ⟨x, y⟩
    change y ∈ (PMF.pure x).support ↔ x = y
    rw [PMF.mem_support_pure_iff, eq_comm]
  map_comp f g := by
    apply RelCat.Hom.ext
    ext ⟨x, z⟩
    exact PMF.mem_support_bind_iff (f x) g z

theorem support_det {X Y : Type u} (f : X ⟶ Y) :
    support.map (deterministic.map f) = RelCat.graphFunctor.map f := by
  apply RelCat.Hom.ext
  ext ⟨x, y⟩
  exact (PMF.mem_support_pure_iff (f x) y).trans eq_comm

/-- Pull a predicate back along a stochastic map by requiring it at every supported output. -/
def sure : (Stoch.{u})ᵒᵖ ⥤ PartOrd.{u} where
  obj X := PartOrd.of (Pred (carrier X.unop))
  map f := PartOrd.ofHom ⟨Kernel.sure f.unop, fun _ _ h x p y hy => h y (p y hy)⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Kernel.sure_det id p
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Kernel.sure_seq g.unop f.unop p

/-- Pull a predicate back along a stochastic map by requiring it at some supported output. -/
def possible : (Stoch.{u})ᵒᵖ ⥤ PartOrd.{u} where
  obj X := PartOrd.of (Pred (carrier X.unop))
  map f := PartOrd.ofHom ⟨Kernel.possible f.unop, by
    rintro _ _ h x ⟨y, hy, hp⟩
    exact ⟨y, hy, h y hp⟩⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Kernel.possible_det id p
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Kernel.possible_seq g.unop f.unop p

end Stoch
end Foundation.Probability
