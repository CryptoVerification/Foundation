module

public import Foundation.Crypto.Semantics.Probability.ObserverBound
public import Foundation.Probability.Relation

/-!
# Explicit failure in truncated execution

A stopped sampler has an explicit failure output. Couple each success
to the same ideal output. This property survives adaptive, state-dependent
continuations even if the law conditional on failure changes with history.
-/

@[expose] public section

namespace Machine.TruncatedExecution
open Foundation.Probability
open scoped ENNReal

variable {α β : Type*}

/-- Complete a failed draw from the ideal law, preserving successful draws. -/
noncomputable def complete (ideal : PMF α) : Option α → PMF α
  | none => ideal
  | some x => PMF.pure x

theorem complete_apply (p : PMF (Option α)) (ideal : PMF α) (x : α) :
    p.bind (complete ideal) x = p none * ideal x + p (some x) := by
  classical
  rw [PMF.bind_apply, tsum_eq_sum (s := {none, some x})]
  · simp [complete]
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    cases y with
    | none => exact (hy.1 rfl).elim
    | some a =>
      have h : x ≠ a := fun e => hy.2 (congrArg some e.symm)
      simp [complete, PMF.pure_apply, h]

/-- The lifted relation constrains the two results on successful branches only. -/
def Agrees (p : PMF (Option α)) (ideal : PMF α) : Prop :=
  RelLift (fun out x => out = none ∨ out = some x) p ideal

variable {p : PMF (Option α)} {ideal : PMF α}

theorem Agrees.of_complete (h : p.bind (complete ideal) = ideal) : Agrees p ideal := by
  rw [← h]
  refine ⟨Coupling.transport p (complete ideal), ?_⟩
  intro z hz
  obtain ⟨o, _, ho⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
  cases o with
  | none => exact .inl rfl
  | some a =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
    exact .inr rfl

theorem Agrees.failure (ideal : PMF α) : Agrees (PMF.pure none) ideal := by
  refine ⟨Coupling.independent _ _, ?_⟩
  intro z hz
  let c := Coupling.independent (PMF.pure (none : Option α)) ideal
  have hl : c.joint.map Prod.fst = PMF.pure none := c.left
  have hm : z.1 ∈ (PMF.pure (none : Option α)).support :=
    hl ▸ (PMF.mem_support_map_iff ..).mpr ⟨z, hz, rfl⟩
  exact .inl ((PMF.mem_support_pure_iff _ _).mp hm)

theorem Agrees.map (h : Agrees p ideal) (f : α → β) :
    Agrees (p.map (Option.map f)) (ideal.map f) := by
  apply RelLift.map h
  rintro _ x (rfl | rfl)
  · exact .inl rfl
  · exact .inr rfl

theorem Agrees.support (h : Agrees p ideal) {x : α} (hx : some x ∈ p.support) :
    x ∈ ideal.support := by
  obtain ⟨c, hc⟩ := h
  rw [← show c.joint.map Prod.fst = p from c.left] at hx
  obtain ⟨z, hz, he⟩ := (PMF.mem_support_map_iff ..).mp hx
  have hs : z.2 = x := by
    rcases hc z hz with hn | hs
    · rw [he] at hn
      cases hn
    · exact Option.some.inj (hs.symm.trans he)
  rw [← show c.joint.map Prod.snd = ideal from c.right]
  exact (PMF.mem_support_map_iff ..).mpr ⟨z, hz, hs⟩

private theorem bind_agree_le (q : PMF α) (f g : α → PMF β) (bad : α → Prop)
    (E : β → Prop) (h : ∀ x ∈ q.support, ¬bad x → f x = g x) :
    eventProb (q.bind f) E ≤ eventProb q bad + eventProb (q.bind g) E := by
  classical
  rw [eventProb_bind_eq, eventProb_bind_eq]
  unfold eventProb
  rw [PMF.toOuterMeasure_apply q, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : q x = 0
  · simp [hx]
  by_cases hb : bad x
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hb, ↓reduceIte]
    calc
      _ ≤ q x * 1 := mul_le_mul' (le_refl _) (eventProb_le_one (f x) E)
      _ ≤ _ := by simp
  · rw [h x ((PMF.mem_support_iff _ _).mpr hx) hb]
    exact le_add_self

/-- The failure probability bounds every event after arbitrary randomized
postprocessing, including observers that detect failure. -/
theorem Agrees.gap (h : Agrees p ideal) (D : Option α → PMF β) (E : β → Prop) :
    probabilityGap (eventProb (p.bind D) E)
      (eventProb ((ideal.map some).bind D) E) ≤ p none := by
  obtain ⟨c, hc⟩ := h
  have hl : c.joint.map Prod.fst = p := c.left
  have hr : c.joint.map Prod.snd = ideal := c.right
  have he : eventProb c.joint (fun z => z.1 = none) = p none := by
    rw [← eventProb_map c.joint Prod.fst (· = none), hl]
    exact PMF.toOuterMeasure_apply_singleton _ _
  have agree : ∀ z ∈ c.joint.support, z.1 ≠ none → D z.1 = D (some z.2) :=
    fun z hz hn => congrArg D ((hc z hz).resolve_left hn)
  unfold probabilityGap
  have left := congrArg (fun q => eventProb (q.bind D) E) hl
  have right := congrArg (fun q => eventProb ((q.map some).bind D) E) hr
  rw [← left, ← right, PMF.bind_map, PMF.bind_map, PMF.bind_map]
  rw [← he]
  exact max_le (tsub_le_iff_right.mpr (bind_agree_le _ _ _ _ _ agree))
    (tsub_le_iff_right.mpr (bind_agree_le _ _ _ _ _ (fun z hz hn => (agree z hz hn).symm)))

theorem Agrees.observers (h : Agrees p ideal) :
    ObserverBound (fun _ => True) p (ideal.map some) (p none) :=
  fun D _ => h.gap D (· = true)

end Machine.TruncatedExecution
