module

public import Foundation.Probability.Relation

/-!
# Contextual equivalence under an observation

Exact replacement through a specified observation. A continuation receives
the entire view in one draw. Keeping an extra correlated component changes
the view and therefore requires a joint-law proof.
-/

@[expose] public section

namespace Foundation.Probability

variable {X Y Z V W T : Type*}

/-- The two laws admit a coupling supported on equal observations. -/
def ContextualEquivalence (p : PMF X) (q : PMF Y) (l : X → V) (r : Y → V) : Prop :=
  RelLift (fun x y => l x = r y) p q

namespace ContextualEquivalence

variable {p : PMF X} {q : PMF Y} {s : PMF Z} {l : X → V} {r : Y → V} {t : Z → V}

theorem iff_map : ContextualEquivalence p q l r ↔ p.map l = q.map r :=
  RelLift.map_eq_iff l r

theorem of_relation {R : X → Y → Prop} (h : RelLift R p q)
    (compatible : ∀ x y, R x y → l x = r y) : ContextualEquivalence p q l r :=
  iff_map.mpr (RelLift.eq_iff.mp (h.map l r compatible))

theorem symm (h : ContextualEquivalence p q l r) : ContextualEquivalence q p r l :=
  iff_map.mpr (iff_map.mp h).symm

theorem trans (h : ContextualEquivalence p q l r) (k : ContextualEquivalence q s r t) :
    ContextualEquivalence p s l t :=
  iff_map.mpr ((iff_map.mp h).trans (iff_map.mp k))

/-- Postcomposition by any common stochastic kernel preserves the law. -/
theorem bind (h : ContextualEquivalence p q l r) (next : Kernel V T) :
    p.bind (fun x => next (l x)) = q.bind (fun y => next (r y)) := by
  simpa only [PMF.bind_map, Function.comp_def] using
    congrArg (fun μ : PMF V => μ.bind next) (iff_map.mp h)

theorem iff_continuations :
    ContextualEquivalence p q l r ↔ ∀ next : Kernel V V,
      p.bind (fun x => next (l x)) = q.bind (fun y => next (r y)) :=
  ⟨fun h => h.bind, fun h => iff_map.mpr (h PMF.pure)⟩

theorem restrict (h : ContextualEquivalence p q l r) (f : V → W) :
    ContextualEquivalence p q (f ∘ l) (f ∘ r) :=
  iff_map.mpr (h.bind (Kernel.det f))

/-- Independent framing uses an actual product law on each side. -/
theorem independent (h : ContextualEquivalence p q l r) (frame : PMF T) :
    ContextualEquivalence (Coupling.independent p frame).joint
      (Coupling.independent q frame).joint (Prod.map l id) (Prod.map r id) := by
  apply iff_map.mpr
  change (p.bind fun x => frame.map (Prod.mk x)).map (Prod.map l id) =
    (q.bind fun y => frame.map (Prod.mk y)).map (Prod.map r id)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map, id_eq]
  exact h.bind (fun v => frame.map (Prod.mk v))

/-- The frame can also be correlated if the *same coupling* preserves it. -/
theorem retain {R : X → Y → Prop} (h : RelLift R p q)
    (visible : ∀ x y, R x y → l x = r y)
    (a : X → W) (b : Y → W) (frame : ∀ x y, R x y → a x = b y) :
    ContextualEquivalence p q (fun x => (l x, a x)) (fun y => (r y, b y)) :=
  of_relation h fun x y hxy => Prod.ext (visible x y hxy) (frame x y hxy)

end ContextualEquivalence
end Foundation.Probability
