import Foundation.Crypto.Semantics.Probability.Coupling
import Foundation.Probability.Predicate

/-! Couplings and relational semantics. Independent sampling is one possible
coupling. Equal marginal laws also admit a shared single draw. The relational
composition rule only needs witnesses on reachable pairs. -/

namespace Foundation.Probability

open CategoryTheory
open scoped ENNReal

universe u v
set_option backward.isDefEq.respectTransparency false

variable {X Y Z W : Type*}

structure Coupling (p : PMF X) (q : PMF Y) where
  joint : PMF (X × Y)
  left : joint.map Prod.fst = p
  right : joint.map Prod.snd = q

namespace Coupling
noncomputable section
variable {p : PMF X} {q : PMF Y}

/-- A directed transport retains the original input and the terminal state. -/
def transport (p : PMF X) (f : Kernel X Y) : Coupling p (p.bind f) where
  joint := p.bind fun x => (f x).map (Prod.mk x)
  left := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (p.bind fun x => (f x).map (Function.const Y x)) = p
    simp only [PMF.map_const, PMF.bind_pure]
  right := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (p.bind fun x => (f x).map id) = _
    simp only [PMF.map_id]

def independent (p : PMF X) (q : PMF Y) : Coupling p q where
  joint := Kernel.tensor (Kernel.state p) (Kernel.state q) ((), ())
  left := (transport p (fun _ => q)).left
  right := (transport p (fun _ => q)).right.trans (PMF.bind_const _ _)

def diagonal (p : PMF X) : Coupling p p where
  joint := p.map fun x => (x, x)
  left := (PMF.map_comp _ _ _).trans (PMF.map_id p)
  right := (PMF.map_comp _ _ _).trans (PMF.map_id p)

/-- A common probability space may carry additional private state. -/
def ofProjections (μ : PMF Z) (l : Z → X) (r : Z → Y) (hl : μ.map l = p) (hr : μ.map r = q) :
    Coupling p q where
  joint := μ.map fun z => (l z, r z)
  left := (PMF.map_comp _ _ _).trans hl
  right := (PMF.map_comp _ _ _).trans hr

def bind (c : Coupling p q) {f : Kernel X Z} {g : Kernel Y W}
    (d : ∀ z : X × Y, Coupling (f z.1) (g z.2)) : Coupling (p.bind f) (q.bind g) where
  joint := c.joint.bind fun z => (d z).joint
  left := by
    rw [PMF.map_bind]
    exact (congrArg (PMF.bind c.joint) (funext fun z => (d z).left)).trans
      ((PMF.bind_map c.joint Prod.fst f).symm.trans (congrArg (fun s => s.bind f) c.left))
  right := by
    rw [PMF.map_bind]
    exact (congrArg (PMF.bind c.joint) (funext fun z => (d z).right)).trans
      ((PMF.bind_map c.joint Prod.snd g).symm.trans (congrArg (fun s => s.bind g) c.right))

theorem gap (c : Coupling p q) (l : X → Prop) (r : Y → Prop) (bad : X × Y → Prop)
    (agree : ∀ z ∈ c.joint.support, ¬bad z → (l z.1 ↔ r z.2)) :
    probabilityGap (eventProb p l) (eventProb q r) ≤ eventProb c.joint bad :=
  coupled_map_gap_le c.joint p q Prod.fst Prod.snd c.left c.right l r bad agree

end
end Coupling

/-- A relation lifted to pairs of probability laws by existence of a joint law. -/
def RelLift (R : X → Y → Prop) (p : PMF X) (q : PMF Y) : Prop :=
  Logic.Pred.fiberExists (fun laws : PMF X × PMF Y => Coupling laws.1 laws.2)
    (fun _ c => Kernel.sure (Kernel.state c.joint) (fun z => R z.1 z.2) ()) (p, q)

namespace RelLift

variable {p : PMF X} {q : PMF Y} {R : X → Y → Prop} {S : Z → W → Prop}

theorem iff_joint (R : X → Y → Prop) (p : PMF X) (q : PMF Y) :
    RelLift R p q ↔ ∃ c : Coupling p q, eventProb c.joint (fun z => R z.1 z.2) = 1 :=
  exists_congr fun c => Kernel.sure_iff_test (Kernel.state c.joint) _ ()

theorem pure {x : X} {y : Y} (h : R x y) : RelLift R (PMF.pure x) (PMF.pure y) := by
  refine ⟨⟨PMF.pure (x,y), PMF.pure_map _ _, PMF.pure_map _ _⟩, ?_⟩
  intro z hz
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
  exact h

theorem bind {f : Kernel X Z} {g : Kernel Y W}
    (h : RelLift R p q) (next : ∀ x ∈ p.support, ∀ y ∈ q.support,
      R x y → RelLift S (f x) (g y)) :
    RelLift S (p.bind f) (q.bind g) := by
  obtain ⟨c, hc⟩ := h
  have witness : ∀ z : X × Y, ∃ d : Coupling (f z.1) (g z.2),
      z ∈ c.joint.support → ∀ t ∈ d.joint.support, S t.1 t.2 := by
    intro z
    by_cases hz : z ∈ c.joint.support
    · have hx : z.1 ∈ p.support := by
        rw [← show c.joint.map Prod.fst = p from c.left]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
      have hy : z.2 ∈ q.support := by
        rw [← show c.joint.map Prod.snd = q from c.right]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
      obtain ⟨d, hd⟩ := next _ hx _ hy (hc z hz)
      exact ⟨d, fun _ => hd⟩
    · exact ⟨Coupling.independent _ _, fun h => (hz h).elim⟩
  choose d hd using witness
  refine ⟨c.bind d, ?_⟩
  exact (Kernel.sure_bind c.joint (fun z => (d z).joint) (fun t => S t.1 t.2)).mpr hd

theorem map (h : RelLift R p q) (f : X → Z) (g : Y → W)
    (next : ∀ x y, R x y → S (f x) (g y)) : RelLift S (p.map f) (q.map g) :=
  h.bind (f := Kernel.det f) (g := Kernel.det g) (fun x _ y _ r => pure (next x y r))

theorem eq_iff {p q : PMF X} : RelLift Eq p q ↔ p = q := by
  constructor
  · rintro ⟨c, hc⟩
    refine c.left.symm.trans (Eq.trans ?_ c.right)
    exact bind_congr_of_support c.joint (Kernel.det Prod.fst) (Kernel.det Prod.snd)
      (fun z hz => congrArg PMF.pure (hc z hz))
  · rintro rfl
    refine ⟨Coupling.diagonal p, ?_⟩
    intro z hz
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rfl

end RelLift

set_option linter.checkUnivs false in
/-- Objects are binary predicates. A morphism is a pair of kernels with
a relational proof, also when the two private state types differ. -/
structure RelationObject where
  left : Type u
  right : Type v
  holds : left → right → Prop

namespace RelationObject

structure Hom (R S : RelationObject.{u, v}) where
  left : Kernel R.left S.left
  right : Kernel R.right S.right
  preserves : ∀ x y, R.holds x y → RelLift S.holds (left x) (right y)

noncomputable section

instance category : Category RelationObject.{u, v} where
  Hom := Hom
  id R := ⟨Kernel.det id, Kernel.det id, fun _ _ h => RelLift.pure h⟩
  comp f g := ⟨Kernel.seq f.left g.left, Kernel.seq f.right g.right, fun x y h =>
    (f.preserves x y h).bind (fun a _ b _ r => g.preserves a b r)⟩
  id_comp f := by simp only [Kernel.id_seq]
  comp_id f := by simp only [Kernel.seq_id]
  assoc f g h := by simp only [Kernel.seq_assoc]

def leftKernel : RelationObject.{u, v} ⥤ Stoch.{u} where
  obj R := Stoch.of R.left
  map f := f.left
  map_id _ := rfl
  map_comp _ _ := rfl

def rightKernel : RelationObject.{u, v} ⥤ Stoch.{v} where
  obj R := Stoch.of R.right
  map f := f.right
  map_id _ := rfl
  map_comp _ _ := rfl

end
end RelationObject
end Foundation.Probability
