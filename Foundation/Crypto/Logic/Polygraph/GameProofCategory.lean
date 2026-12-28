module

public import Foundation.Crypto.Logic.Polygraph.GameCategory
public import Foundation.Crypto.Logic.Polygraph.GameProofHigher
public import Foundation.Logic.PredicateFunctor

/-!
# The category of directed game proofs

Directed game proofs indexed by the current validity of their named
requirements. Only a cell with all of its own requirements discharged may
identify two checked paths. Its conditions may include internal obligations
absent from both endpoints. Repeated charges remain a multiset.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements

open CategoryTheory
open scoped ENNReal

universe u v

variable {Vertex Atom Req Budget Idx : Type} [DecidableEq Req]
  {L : Layout Vertex Atom Req Budget} {R : Idx → Relator L}
  {P : Req → Prop} {a b c d : Vertex}

omit [DecidableEq Req] in
theorem holds_iff (P : Req → Prop) (s : Finset Req) :
    Holds P s ↔ (show Foundation.Logic.Pred Req from fun x => x ∈ s) ≤ P := Iff.rfl

theorem Holds.union {s t : Finset Req} (h : Holds P s) (k : Holds P t) :
    Holds P (s ∪ t) := by
  intro r hr
  exact (Finset.mem_union.mp hr).elim (h r) (k r)

structure Checked (L : Layout Vertex Atom Req Budget) (P : Req → Prop) (a b : Vertex) where
  plan : Plan L a b
  valid : Holds P (plan.needs L)

namespace Checked

def identity (a : Vertex) : Checked L P a a :=
  ⟨.identity a, fun _ h => (Finset.notMem_empty _ h).elim⟩

def seq (f : Checked L P a b) (g : Checked L P b c) : Checked L P a c :=
  ⟨.seq f.plan g.plan, f.valid.union g.valid⟩

def setoid (R : Idx → Relator L) (P : Req → Prop) (a b : Vertex) :
    Setoid (Checked L P a b) where
  r f g := ∃ e : Cell L R f.plan g.plan, Holds P (e.needs L R)
  iseqv := ⟨fun f => ⟨.refl _, f.valid⟩, fun ⟨e, h⟩ => ⟨.symm e, h⟩,
    fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨.trans e e', h.union h'⟩⟩

end Checked

/-- Indexing the type by the relators and conditions keeps unrelated
presentations from sharing a category instance on the same vertex type. -/
structure Site (R : Idx → Relator L) (P : Req → Prop) where
  vertex : Vertex

namespace Site

def Hom (X Y : Site R P) := Quotient (Checked.setoid R P X.vertex Y.vertex)

def comp {X Y Z : Site R P} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.liftOn₂ f g (fun p q => Quotient.mk _ (p.seq q))
    (fun _ _ _ _ ⟨e, he⟩ ⟨e', he'⟩ => Quotient.sound ⟨.seq e e', he.union he'⟩)

instance category (R : Idx → Relator L) (P : Req → Prop) : Category (Site R P) where
  Hom := Hom
  id X := Quotient.mk _ (Checked.identity X.vertex)
  comp := comp
  id_comp f := Quotient.inductionOn f fun p => Quotient.sound ⟨.leftUnit p.plan, p.valid⟩
  comp_id f := Quotient.inductionOn f fun p => Quotient.sound ⟨.rightUnit p.plan, p.valid⟩
  assoc f g h := Quotient.inductionOn f fun p => Quotient.inductionOn g fun q =>
    Quotient.inductionOn h fun r =>
      Quotient.sound ⟨.assoc p.plan q.plan r.plan, (p.valid.union q.valid).union r.valid⟩

abbrev atVertex (R : Idx → Relator L) (P : Req → Prop) (a : Vertex) : Site R P := ⟨a⟩

def arrow (R : Idx → Relator L) (p : Plan L a b) (hp : Holds P (p.needs L)) :
    atVertex R P a ⟶ atVertex R P b := Quotient.mk _ ⟨p, hp⟩

theorem arrow_eq_iff (p q : Plan L a b) (hp : Holds P (p.needs L)) (hq : Holds P (q.needs L)) :
    arrow R p hp = arrow R q hq ↔ ∃ e : Cell L R p q, Holds P (e.needs L R) := Quotient.eq

theorem arrow_seq (p : Plan L a b) (q : Plan L b c)
    (hp : Holds P (p.needs L)) (hq : Holds P (q.needs L)) :
    arrow R (.seq p q) (hp.union hq) = arrow R p hp ≫ arrow R q hq := rfl

def charges {X Y : Site R P} (f : X ⟶ Y) : Multiset Budget :=
  Quotient.liftOn f (fun p => p.plan.charges L) fun _ _ ⟨e, _⟩ => e.charge_eq L R

theorem charges_comp {X Y Z : Site R P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    charges (f ≫ g) = charges f + charges g :=
  Quotient.inductionOn f fun _ => Quotient.inductionOn g fun _ => rfl

end Site

/-- To interpret all checked game proofs, supply the action of the plan
language and verify only the given comparison generators. -/
structure Action (R : Idx → Relator L) (P : Req → Prop) (C : Type u) [Category.{v} C] where
  obj : Vertex → C
  map : ∀ {a b} (p : Plan L a b), Holds P (p.needs L) → (obj a ⟶ obj b)
  identity : ∀ a h, map (.identity a) h = 𝟙 (obj a)
  seq : ∀ {a b c} (p : Plan L a b) (q : Plan L b c) h,
    map (.seq p q) h =
      map p (h.restrict Finset.subset_union_left) ≫ map q (h.restrict Finset.subset_union_right)
  rule : ∀ i hl hr, Holds P (R i).needs → map (R i).left hl = map (R i).right hr

namespace Action

variable {C : Type u} [Category.{v} C]

theorem map_cell (A : Action R P C) : {a b : Vertex} → {p q : Plan L a b} →
    (e : Cell L R p q) → (h : Holds P (e.needs L R)) →
    A.map p (h.restrict (e.endpoint_needs L R).1) =
      A.map q (h.restrict (e.endpoint_needs L R).2)
  | _, _, _, _, .rule i, h => A.rule i _ _
      (fun _ hr => h _ (Finset.mem_union_right _ hr))
  | _, _, _, _, .refl _, _ => rfl
  | _, _, _, _, .symm e, h => (A.map_cell e h).symm
  | _, _, _, _, .trans e e', h =>
      (A.map_cell e (h.restrict Finset.subset_union_left)).trans
        (A.map_cell e' (h.restrict Finset.subset_union_right))
  | _, _, _, _, .seq e e', h => by
      rw [A.seq, A.seq]
      exact congrArg₂ (· ≫ ·) (A.map_cell e (h.restrict Finset.subset_union_left))
        (A.map_cell e' (h.restrict Finset.subset_union_right))
  | _, _, _, _, .assoc _ _ _, _ => by simp only [A.seq, Category.assoc]
  | _, _, _, _, .leftUnit _, _ => by rw [A.seq, A.identity, Category.id_comp]
  | _, _, _, _, .rightUnit _, _ => by rw [A.seq, A.identity, Category.comp_id]

def functor (A : Action R P C) : Site R P ⥤ C where
  obj X := A.obj X.vertex
  map f := Quotient.liftOn f (fun p => A.map p.plan p.valid)
    (fun _ _ ⟨e, he⟩ => A.map_cell e he)
  map_id X := A.identity X.vertex _
  map_comp f g := Quotient.inductionOn f fun p => Quotient.inductionOn g fun q =>
    A.seq p.plan q.plan (p.valid.union q.valid)

theorem map_arrow (A : Action R P C) (p : Plan L a b) (h : Holds P (p.needs L)) :
    A.functor.map (Site.arrow R p h) = A.map p h := rfl

end Action

noncomputable def HigherModel.action {price : Budget → ℝ≥0∞} (M : HigherModel L R P price) :
    Action R P Observed.{0} where
  obj := M.base.game
  map p h := (evaluate M.base p h).arrow
  identity _ _ := rfl
  seq _ _ _ := rfl
  rule i hl hr h := (Path.arrow_eq_iff _ _).mpr ⟨M.comparison i hl hr h⟩

theorem HigherModel.loss_map {price : Budget → ℝ≥0∞} (M : HigherModel L R P price)
    {X Y : Site R P} (f : X ⟶ Y) :
    (M.action.functor.map f).loss = totalCharge price (Site.charges f) :=
  Quotient.inductionOn f fun p => evaluate_loss M.base p.plan p.valid

end CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements
