module

public import Foundation.Probability.Coupling
public import Foundation.Probability.Predicate

/-!
# Lifting relations to distributions

A coupling supported on a relation witnesses the lifted relation. Gluing such witnesses over a
shared marginal proves that lifting preserves composition. The resulting functor on relations
is faithful. A relation can also serve as the invariant of a pair of stochastic maps.
-/

@[expose] public section

namespace Foundation.Probability

open CategoryTheory
open scoped ENNReal

universe u v

variable {X Y Z W : Type*}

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
  refine ⟨⟨PMF.pure (x, y), PMF.pure_map _ _, PMF.pure_map _ _⟩, ?_⟩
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

namespace RelLift

variable {p : PMF X} {q : PMF Y} {r : PMF Z} {R : X → Y → Prop} {S : Y → Z → Prop}

theorem map_eq_iff (f : X → Z) (g : Y → Z) :
    RelLift (fun x y => f x = g y) p q ↔ p.map f = q.map g := by
  constructor
  · exact fun h => eq_iff.mp (h.map f g fun _ _ hxy => hxy)
  · exact fun h => ⟨Coupling.ofMapEq f g h, Coupling.ofMapEq_agrees f g h⟩

/-- Glue at the joint laws, retaining either original pair as a marginal. -/
theorem comp (hR : RelLift R p q) (hS : RelLift S q r) :
    RelLift (Relation.Comp R S) p r := by
  obtain ⟨c, hc⟩ := hR
  obtain ⟨d, hd⟩ := hS
  have h : c.joint.map Prod.snd = d.joint.map Prod.fst := c.right.trans d.left.symm
  let e := Coupling.ofMapEq Prod.snd Prod.fst h
  let l := fun z : (X × Y) × (Y × Z) => z.1.1
  let k := fun z : (X × Y) × (Y × Z) => z.2.2
  have hl : e.joint.map l = p := (PMF.map_comp Prod.fst e.joint Prod.fst).symm.trans
    ((congrArg (fun μ => PMF.map Prod.fst μ) e.left).trans c.left)
  have hk : e.joint.map k = r := (PMF.map_comp Prod.snd e.joint Prod.snd).symm.trans
    ((congrArg (fun μ => PMF.map Prod.snd μ) e.right).trans d.right)
  refine ⟨Coupling.ofProjections e.joint l k hl hk, ?_⟩
  intro t ht
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff (fun z => (l z, k z)) e.joint t).mp ht
  have h₁ : z.1 ∈ c.joint.support := by
    rw [← e.left]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
  have h₂ : z.2 ∈ d.joint.support := by
    rw [← e.right]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩
  have he : z.1.2 = z.2.1 := Coupling.ofMapEq_agrees _ _ h z hz
  refine ⟨z.1.2, hc z.1 h₁, ?_⟩
  change S z.1.2 z.2.2
  rw [he]
  exact hd z.2 h₂

/-- Select an intermediate value on each supported pair. Nonempty support
supplies a default for the remaining pairs, even when Y is arbitrary. -/
theorem factor (h : RelLift (Relation.Comp R S) p r) :
    ∃ q : PMF Y, RelLift R p q ∧ RelLift S q r := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨z₀, hz₀⟩ := c.joint.support_nonempty
  obtain ⟨y₀, _⟩ := hc z₀ hz₀
  have hmid : ∀ z : X × Z, ∃ y, z ∈ c.joint.support → R z.1 y ∧ S y z.2 := by
    intro z
    by_cases hz : z ∈ c.joint.support
    · obtain ⟨y, hy⟩ := hc z hz
      exact ⟨y, fun _ => hy⟩
    · exact ⟨y₀, fun h => (hz h).elim⟩
  choose m hm using hmid
  refine ⟨c.joint.map m, ⟨Coupling.ofProjections c.joint Prod.fst m c.left rfl, ?_⟩,
    ⟨Coupling.ofProjections c.joint m Prod.snd rfl c.right, ?_⟩⟩
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff (fun z : X × Z => (z.1, m z)) c.joint t).mp ht
    exact (hm z hz).1
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff (fun z : X × Z => (m z, z.2)) c.joint t).mp ht
    exact (hm z hz).2

theorem comp_iff :
    RelLift (Relation.Comp R S) p r ↔ ∃ q : PMF Y, RelLift R p q ∧ RelLift S q r :=
  ⟨factor, fun ⟨_, hR, hS⟩ => hR.comp hS⟩

/-- The relation lifting of the discrete probability functor. -/
def functor : RelCat.{u} ⥤ RelCat.{u} where
  obj X := PMF X
  map f := .ofRel {pq | RelLift (fun x y => (x, y) ∈ f.rel) pq.1 pq.2}
  map_id _ := by
    apply RelCat.Hom.ext
    ext ⟨p, q⟩
    exact eq_iff
  map_comp f g := by
    apply RelCat.Hom.ext
    ext ⟨p, r⟩
    exact comp_iff (R := fun x y => (x, y) ∈ f.rel) (S := fun y z => (y, z) ∈ g.rel)

theorem graph_iff (f : X → Y) : RelLift (fun x y => f x = y) p q ↔ p.map f = q := by
  simpa only [id_eq, PMF.map_id] using (map_eq_iff (p := p) (q := q) f id)

theorem map_graph {A B : Type u} (f : A ⟶ B) :
    functor.map (RelCat.graphFunctor.map f) =
      RelCat.graphFunctor.map (↾PMF.map f) := by
  apply RelCat.Hom.ext
  ext ⟨p, q⟩
  exact graph_iff f

theorem pure_iff {x : X} {y : Y} :
    RelLift R (PMF.pure x) (PMF.pure y) ↔ R x y := by
  refine ⟨?_, pure⟩
  rintro ⟨c, hc⟩
  obtain ⟨z, hz⟩ := c.joint.support_nonempty
  have hx : z.1 = x := (PMF.mem_support_pure_iff _ _).mp (by
    rw [← show c.joint.map Prod.fst = PMF.pure x from c.left]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩)
  have hy : z.2 = y := (PMF.mem_support_pure_iff _ _).mp (by
    rw [← show c.joint.map Prod.snd = PMF.pure y from c.right]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩)
  rw [← hx, ← hy]
  exact hc z hz

instance : functor.{u}.Faithful where
  map_injective {A B} f g h := by
    apply RelCat.Hom.ext
    ext ⟨x, y⟩
    have he := congrArg (fun r => (PMF.pure x, PMF.pure y) ∈ RelCat.Hom.rel
      (X := functor.obj A) (Y := functor.obj B) r) h
    exact (pure_iff (R := fun x y => (x, y) ∈ f.rel) (x := x) (y := y)).symm.trans
      ((Iff.of_eq he).trans (pure_iff (R := fun x y => (x, y) ∈ g.rel) (x := x) (y := y)))

end RelLift

-- The two state spaces need not live in the same universe.
set_option linter.checkUnivs false in
/-- Objects are binary predicates. A morphism is a pair of kernels with
a relational proof, also when the two private state types differ. -/
structure RelationObject where
  /-- The left state space. -/
  left : Type u
  /-- The right state space, possibly in another universe. -/
  right : Type v
  /-- The invariant relating a pair of states. -/
  holds : left → right → Prop

namespace RelationObject

/-- Two stochastic maps that preserve the relation in the sense of `RelLift`. -/
structure Hom (R S : RelationObject.{u, v}) where
  /-- The transition of the left state. -/
  left : Kernel R.left S.left
  /-- The transition of the right state. -/
  right : Kernel R.right S.right
  /-- Related inputs admit a coupling supported on related outputs. -/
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

/-- Project a relation and its morphisms to their left stochastic systems. -/
def leftKernel : RelationObject.{u, v} ⥤ Stoch.{u} where
  obj R := Stoch.of R.left
  map f := f.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Project a relation and its morphisms to their right stochastic systems. -/
def rightKernel : RelationObject.{u, v} ⥤ Stoch.{v} where
  obj R := Stoch.of R.right
  map f := f.right
  map_id _ := rfl
  map_comp _ _ := rfl

end
end RelationObject
end Foundation.Probability
