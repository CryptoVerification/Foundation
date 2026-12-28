module

public import Foundation.Crypto.Semantics.Probability.GeneralVariationObservers
public import Foundation.Logic.Predicate
public import Foundation.Probability.Category
public import Mathlib.Topology.EMetricSpace.Defs

/-!
# Admissible observations

Observations with an explicit admissibility predicate. States push
forward and permitted tests pull back. Forgetting the test closure gives
the underlying stochastic transformation.
-/

@[expose] public section

namespace Foundation.Probability
open CategoryTheory
open scoped ENNReal

universe u

structure ObserverSpace where
  Value : Type u
  allowed : Logic.Pred (Kernel Value Bool)

namespace ObserverSpace
noncomputable section

variable {X Y Z : ObserverSpace.{u}}

structure Hom (X Y : ObserverSpace.{u}) where
  kernel : Kernel X.Value Y.Value
  closed : ∀ o, Y.allowed o → X.allowed (Kernel.seq kernel o)

@[ext] theorem Hom.ext {f g : Hom X Y} (h : f.kernel = g.kernel) : f = g := by
  cases f; cases g; congr

instance category : Category ObserverSpace.{u} where
  Hom := Hom
  id X := ⟨Kernel.det id, fun o h => by rw [Kernel.id_seq]; exact h⟩
  comp f g := ⟨Kernel.seq f.kernel g.kernel, fun o h => by
    rw [Kernel.seq_assoc]
    exact f.closed _ (g.closed o h)⟩
  id_comp f := Hom.ext (Kernel.id_seq f.kernel)
  comp_id f := Hom.ext (Kernel.seq_id f.kernel)
  assoc f g h := Hom.ext (Kernel.seq_assoc f.kernel g.kernel h.kernel)

def forget : ObserverSpace.{u} ⥤ Stoch.{u} where
  obj X := Stoch.of X.Value
  map f := f.kernel
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forget.Faithful where
  map_injective := Hom.ext

/-- If every Boolean test is permitted, every kernel is admissible. -/
def unrestricted : Stoch.{u} ⥤ ObserverSpace.{u} where
  obj X := ⟨Stoch.carrier X, ⊤⟩
  map f := ⟨f, fun _ _ => trivial⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

def states : ObserverSpace.{u} ⥤ Type u where
  obj X := PMF X.Value
  map f := ↾fun p => p.bind f.kernel
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro p
    exact PMF.bind_pure p
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    exact (PMF.bind_bind p f.kernel g.kernel).symm

abbrev Test (X : ObserverSpace.{u}) := {o : Kernel X.Value Bool // X.allowed o}

def tests : (ObserverSpace.{u})ᵒᵖ ⥤ Type u where
  obj X := X.unop.Test
  map f := ↾fun o => ⟨Kernel.seq f.unop.kernel o.val, f.unop.closed _ o.property⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro o
    exact Subtype.ext (Kernel.id_seq o.val)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro o
    exact Subtype.ext (Kernel.seq_assoc g.unop.kernel f.unop.kernel o.val)

def accepts (X : ObserverSpace.{u}) (p : PMF X.Value) (o : X.Test) : ℝ≥0∞ :=
  eventProb (p.bind o.val) (· = true)

theorem pair (f : X ⟶ Y) (p : PMF X.Value) (o : Y.Test) :
    Y.accepts (states.map f p) o = X.accepts p (tests.map f.op o) := by
  exact congrArg (fun q => eventProb q (· = true)) (PMF.bind_bind p f.kernel o.val)

theorem accepts_eq_wp (p : PMF X.Value) (o : X.Test) :
    X.accepts p o = Kernel.wp (Kernel.state p) (Kernel.test o.val (· = true)) () :=
  congrFun (Kernel.test_seq (Kernel.state p) o.val (· = true)) ()

/-- The least bound over the *specified* observers. An empty class gives zero. -/
def distance (X : ObserverSpace.{u}) (p q : PMF X.Value) : ℝ≥0∞ :=
  ⨆ o : X.Test, observerGap p q o.val

theorem distance_le_iff (X : ObserverSpace.{u}) (p q : PMF X.Value) (ε : ℝ≥0∞) :
    X.distance p q ≤ ε ↔ ObserverBound X.allowed p q ε := by
  refine iSup_le_iff.trans ?_
  exact ⟨fun h o ho => h ⟨o, ho⟩, fun h o => h o.val o.property⟩

theorem bound (X : ObserverSpace.{u}) (p q : PMF X.Value) :
    ObserverBound X.allowed p q (X.distance p q) :=
  (X.distance_le_iff _ _ _).mp le_rfl

theorem contraction (f : X ⟶ Y) (p q : PMF X.Value) :
    Y.distance (states.map f p) (states.map f q) ≤ X.distance p q :=
  (Y.distance_le_iff _ _ _).mpr ((X.bound p q).bind f.kernel f.closed)

/-- The space of laws depends on the observer class. Two distinct laws
may have distance zero in this space. -/
structure State (X : ObserverSpace.{u}) where
  law : PMF X.Value

instance stateMetric (X : ObserverSpace.{u}) : PseudoEMetricSpace X.State where
  edist p q := X.distance p.law q.law
  edist_self p := le_bot_iff.mp ((X.distance_le_iff _ _ 0).mpr (ObserverBound.of_eq _ rfl))
  edist_comm p q := by
    unfold distance observerGap probabilityGap
    exact iSup_congr fun _ => max_comm _ _
  edist_triangle p q r := by
    apply (X.distance_le_iff _ _ _).mpr
    intro o ho
    exact (probabilityGap.triangle _ (eventProb (q.law.bind o) (· = true)) _).trans
      (add_le_add (X.bound p.law q.law o ho) (X.bound q.law r.law o ho))

theorem distance_le_variation (X : ObserverSpace.{0}) (p q : PMF X.Value) :
    X.distance p q ≤ GeneralKernelVariation.variation p q :=
  (X.distance_le_iff _ _ _).mpr fun o _ => GeneralKernelVariation.all_observers_bound p q o trivial

end
end ObserverSpace
end Foundation.Probability
