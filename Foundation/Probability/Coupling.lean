module

public import Foundation.Probability.Conditional
public import Foundation.Probability.Events

/-!
# Couplings of discrete probability laws

A coupling records a joint law together with its two prescribed marginals. It can share samples,
use independent draws or align two observations that have the same distribution.
-/

@[expose] public section

namespace Foundation.Probability

open scoped ENNReal

/-- Events which agree outside a bad event differ in probability by at most
that bad event. Agreement is required only on reachable outcomes. -/
theorem coupled_event_gap_le {α : Type*} (joint : PMF α)
    (left right bad : α → Prop)
    (agree : ∀ outcome ∈ joint.support, ¬bad outcome → (left outcome ↔ right outcome)) :
    probabilityGap (eventProb joint left) (eventProb joint right) ≤ eventProb joint bad := by
  have hl : eventProb joint left ≤ eventProb joint bad + eventProb joint right := by
    calc
      _ ≤ eventProb joint (fun outcome => bad outcome ∨ right outcome) := by
        apply eventProb_mono_of_support
        intro outcome ho hleft
        by_cases hb : bad outcome
        · exact Or.inl hb
        · exact Or.inr ((agree outcome ho hb).mp hleft)
      _ ≤ _ := eventProb_or_le joint bad right
  have hr : eventProb joint right ≤ eventProb joint bad + eventProb joint left := by
    calc
      _ ≤ eventProb joint (fun outcome => bad outcome ∨ left outcome) := by
        apply eventProb_mono_of_support
        intro outcome ho hright
        by_cases hb : bad outcome
        · exact Or.inl hb
        · exact Or.inr ((agree outcome ho hb).mpr hright)
      _ ≤ _ := eventProb_or_le joint bad left
  exact max_le (tsub_le_iff_right.mpr hl) (tsub_le_iff_right.mpr hr)

/-- Different hidden state types are allowed. The supplied common law must
have the two claimed marginal distributions; equality of observations outside
bad then gives the same error, without a factor of two. -/
theorem coupled_map_gap_le {Joint Left Right : Type*}
    (joint : PMF Joint) (leftLaw : PMF Left) (rightLaw : PMF Right)
    (projectLeft : Joint → Left) (projectRight : Joint → Right)
    (leftMarginal : joint.map projectLeft = leftLaw)
    (rightMarginal : joint.map projectRight = rightLaw)
    (leftEvent : Left → Prop) (rightEvent : Right → Prop) (bad : Joint → Prop)
    (agree : ∀ outcome ∈ joint.support, ¬bad outcome →
      (leftEvent (projectLeft outcome) ↔ rightEvent (projectRight outcome))) :
    probabilityGap (eventProb leftLaw leftEvent) (eventProb rightLaw rightEvent) ≤
      eventProb joint bad := by
  rw [← leftMarginal, ← rightMarginal, eventProb_map, eventProb_map]
  exact coupled_event_gap_le joint _ _ bad agree

variable {X Y Z W : Type*}

/-- A law on pairs whose projections have the specified distributions. -/
structure Coupling (p : PMF X) (q : PMF Y) where
  /-- The distribution of the paired outcomes. -/
  joint : PMF (X × Y)
  /-- Projecting to the first outcome recovers the left law. -/
  left : joint.map Prod.fst = p
  /-- Projecting to the second outcome recovers the right law. -/
  right : joint.map Prod.snd = q

namespace Coupling
noncomputable section
variable {p : PMF X} {q : PMF Y}

/-- A directed transport retains the original input and the terminal state. -/
def transport (p : PMF X) (f : Kernel X Y) : Coupling p (p.bind f) where
  joint := Kernel.joint p f
  left := by
    simp only [Kernel.joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (p.bind fun x => (f x).map (Function.const Y x)) = p
    simp only [PMF.map_const, PMF.bind_pure]
  right := by
    simp only [Kernel.joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (p.bind fun x => (f x).map id) = _
    simp only [PMF.map_id]

/-- Pair independent draws from the two given laws. -/
def independent (p : PMF X) (q : PMF Y) : Coupling p q where
  joint := Kernel.tensor (Kernel.state p) (Kernel.state q) ((), ())
  left := (transport p (fun _ => q)).left
  right := (transport p (fun _ => q)).right.trans (PMF.bind_const _ _)

/-- Draw once and retain the same value on both sides. -/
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

/-- Extend a coupling by a choice of coupled continuations for each pair of outcomes. -/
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

/-- Align laws with the same image by resampling the second law in the
fiber selected by the first. -/
def ofMapEq (f : X → Z) (g : Y → Z) (h : p.map f = q.map g) :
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

end
end Coupling
end Foundation.Probability
