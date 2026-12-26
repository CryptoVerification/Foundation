import Foundation.Crypto.Semantics.Probability.Relational

/-! A discrete law can be reconstructed by first sampling its image,
then conditioning on that image. This gives compatible couplings along a
common marginal, so lifting a composite relation is exactly composition of
the lifted relations. The intermediate type need not be inhabited in advance. -/

namespace Foundation.Probability

open CategoryTheory
open scoped ENNReal

universe u
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type*}

namespace Kernel

/-- The conditional law on a fiber. At observations of zero probability
the original law is used as a total extension. -/
noncomputable def conditional (p : PMF X) (f : X → Y) : Kernel Y X := by
  classical
  exact fun y => if h : y ∈ (p.map f).support then
    p.filter (f ⁻¹' {y}) (by
      obtain ⟨x, hx, hxy⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact ⟨x, hxy, hx⟩)
  else p

theorem mem_conditional {p : PMF X} {f : X → Y} {y : Y}
    (hy : y ∈ (p.map f).support) (x : X) :
    x ∈ (conditional p f y).support ↔ f x = y ∧ x ∈ p.support := by
  rw [conditional, dif_pos hy, PMF.mem_support_filter_iff]
  rfl

theorem conditional_mass (p : PMF X) (f : X → Y) (y : Y) (x : X) :
    p.map f y * conditional p f y x = (f ⁻¹' {y}).indicator p x := by
  by_cases hy : y ∈ (p.map f).support
  · rw [conditional, dif_pos hy, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
      ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, mul_comm,
      mul_assoc, ENNReal.inv_mul_cancel ((PMF.mem_support_iff _ _).mp hy)
        ((p.map f).apply_ne_top y), mul_one]
  · rw [show p.map f y = 0 from (PMF.apply_eq_zero_iff _ _).mpr hy, zero_mul]
    symm
    apply Set.indicator_apply_eq_zero.mpr
    intro hx
    apply (PMF.apply_eq_zero_iff _ _).mpr
    exact fun hs => hy ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, hs, hx⟩)

theorem bind_conditional (p : PMF X) (f : X → Y) :
    (p.map f).bind (conditional p f) = p := by
  apply PMF.ext
  intro x
  rw [PMF.bind_apply, tsum_eq_single (f x)]
  · rw [conditional_mass, Set.indicator_of_mem (show x ∈ f ⁻¹' {f x} from rfl)]
  · intro y hy
    rw [conditional_mass, Set.indicator_of_notMem (show x ∉ f ⁻¹' {y} from Ne.symm hy)]

end Kernel

namespace Coupling

variable {p : PMF X} {q : PMF Y}

/-- Align laws with the same image by resampling the second law in the
fiber selected by the first. -/
noncomputable def ofMapEq (f : X → Z) (g : Y → Z) (h : p.map f = q.map g) :
    Coupling p q where
  joint := (transport p (Kernel.conditional q g ∘ f)).joint
  left := (transport p (Kernel.conditional q g ∘ f)).left
  right := by
    rw [(transport p (Kernel.conditional q g ∘ f)).right, ← PMF.bind_map, h]
    exact Kernel.bind_conditional q g

theorem ofMapEq_agrees (f : X → Z) (g : Y → Z) (h : p.map f = q.map g)
    (z : X × Y) (hz : z ∈ (ofMapEq f g h).joint.support) : f z.1 = g z.2 := by
  obtain ⟨x, hx, hz⟩ := (PMF.mem_support_bind_iff p
    (fun x => (Kernel.conditional q g (f x)).map (Prod.mk x)) z).mp hz
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  have hf : f x ∈ (q.map g).support := by
    rw [← h]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
  exact ((Kernel.mem_conditional hf y).mp hy).1.symm

end Coupling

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

end Foundation.Probability
