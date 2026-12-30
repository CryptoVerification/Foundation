module

public import Foundation.Crypto.Logic.Polygraph.ResearchMixedLocal

/-!
# Exact guards for finite-input comparison

All detours are made of rules extracted from the two original walks.
Intermediate circuits introduce no new requirements.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput
open Foundation.Logic.Polygraph
open CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements
open Foundation.Probability
set_option maxHeartbeats 900000
variable {Box Req Budget Rule : Type} {s : Signature Box Req Budget}
variable {r : Rule → Relator s} {a b : Port s} {p q : Circuit s a b}
variable [DecidableEq Req]

theorem step_label (u : Step (rules r) p q) (i : Rule) (hi : i ∈ labelsStep u) :
    (r i).support ⊆ u.support := by
  induction u with
  | root v => cases v with
    | rule j =>
      cases j with
      | inl j =>
        have e : i = j := List.mem_singleton.mp hi
        subst i
        exact Finset.Subset.refl _
      | inr j => exact False.elim (List.not_mem_nil hi)
  | seqLeft u f ih | tensorLeft u f ih =>
    exact (ih hi).trans Finset.subset_union_left
  | seqRight f u ih | tensorRight f u ih =>
    exact (ih hi).trans Finset.subset_union_right

theorem path_label (w : Walk r p q) (i : Rule) (hi : i ∈ labels w) :
    (r i).support ⊆ RewriteTrack.support w := by
  induction w with
  | refl => exact False.elim (List.not_mem_nil hi)
  | step u => exact step_label u i hi
  | inv _ ih => exact ih hi
  | comp u v ih jh =>
    rcases List.mem_append.mp hi with h | h
    · exact (ih h).trans Finset.subset_union_left
    · exact (jh h).trans Finset.subset_union_right

variable {ids : List Rule} {U : Finset Req}
variable (allowed : ∀ i ∈ ids, (r i).support ⊆ U)

include allowed in
theorem step_guard (u : Step (rules (restrict r ids)) p q)
    (edge : p.needs ⊆ U ∨ q.needs ⊆ U) : (widenStep ids u).support ⊆ U := by
  induction u with
  | root v => cases v with
    | rule j =>
      cases j with
      | inl j => exact allowed j.val j.property
      | inr j => cases j; exact Finset.empty_subset _
  | seqLeft u f ih | tensorLeft u f ih =>
    simp only [Circuit.needs, Finset.union_subset_iff] at edge
    exact Finset.union_subset (ih (edge.imp And.left And.left)) (edge.elim And.right And.right)
  | seqRight f u ih | tensorRight f u ih =>
    simp only [Circuit.needs, Finset.union_subset_iff] at edge
    exact Finset.union_subset (edge.elim And.left And.left) (ih (edge.imp And.right And.right))

include allowed in
theorem walk_guard (x : Walk (restrict r ids) p q)
    (edge : p.needs ⊆ U ∨ q.needs ⊆ U) : RewriteTrack.support (widen ids x) ⊆ U := by
  induction x with
  | refl => exact edge.elim id id
  | step u => exact step_guard allowed u edge
  | inv _ ih => exact ih edge.symm
  | comp x y ih jh =>
    rcases edge with h | h
    · have l := ih (.inl h)
      exact Finset.union_subset l (jh (.inl ((RewriteTrack.boundaries _).2.trans l)))
    · have z := jh (.inr h)
      exact Finset.union_subset (ih (.inr ((RewriteTrack.boundaries _).1.trans z))) z

variable [DecidableEq Box] [DecidableEq s.PortAtom]

include allowed in
theorem lift_guard {x y : Walk (restrict r ids) p q}
    (c : Comparison (localReps ids r) x y) (start : p.needs ⊆ U) :
    PresentedCell.support (lift ids c) ⊆ U := by
  induction c with
  | refl => exact walk_guard allowed _ (.inl start)
  | @generator _ _ u v g =>
    exact Finset.union_subset (walk_guard allowed u (.inl start)) (walk_guard allowed v (.inl start))
  | symm _ ih => exact ih start
  | trans _ _ ih jh => exact Finset.union_subset (ih start) (jh start)
  | comp c d ih jh =>
    have l := ih start
    have edge := (RewriteTrack.boundaries _).2.trans
      ((PresentedCell.boundaries (lift ids c)).1.trans l)
    exact Finset.union_subset l (jh edge)
  | @inverse _ _ u _ c ih =>
    have one := walk_guard allowed u (.inr start)
    exact ih ((RewriteTrack.boundaries _).1.trans one)
  | assoc x y z =>
    have l := walk_guard allowed x (.inl start)
    have mid := walk_guard allowed y (.inl ((RewriteTrack.boundaries _).2.trans l))
    have last := walk_guard allowed z (.inl ((RewriteTrack.boundaries _).2.trans mid))
    exact Finset.union_subset (Finset.union_subset l mid) last
  | leftUnit x | rightUnit x | rightInv x => exact walk_guard allowed x (.inl start)
  | leftInv x => exact walk_guard allowed x (.inr start)

theorem cast_support {x y x' y' : Walk r p q} (h : x = x') (k : y = y')
    (c : PresentedCell (basis r) x y) :
    PresentedCell.support (show PresentedCell (basis r) x' y' from h ▸ k ▸ c) =
      PresentedCell.support c := by
  cases h
  cases k
  rfl

theorem generate_support (x y : Walk r p q) :
    PresentedCell.support (generate x y) = RewriteTrack.support x ∪ RewriteTrack.support y := by
  apply Finset.Subset.antisymm _ (Finset.union_subset (generate x y).boundaries.1
    (generate x y).boundaries.2)
  let pool := labels x ++ labels y
  have hx : labels x ⊆ pool := fun _ h => List.mem_append_left _ h
  have hy : labels y ⊆ pool := fun _ h => List.mem_append_right _ h
  let c := MixedCompletion.compare (localReps pool r) (narrow pool x hx) (narrow pool y hy)
  refine (cast_support (roundtrip pool x hx) (roundtrip pool y hy) (lift pool c)).le.trans ?_
  apply lift_guard _ _ ((RewriteTrack.boundaries x).1.trans Finset.subset_union_left)
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact (path_label x i h).trans Finset.subset_union_left
  · exact (path_label y i h).trans Finset.subset_union_right

/-- No guard outside the two input walks must be revalidated, even in
a stateful model with retained correlated history. -/
theorem automatic_joint {State Context : Type} {old updated : Req → Prop}
    {Value : s.PortAtom → Type} (model : CheckedModel r updated Value State)
    (x y : Walk r p q) (changed : Finset Req)
    (cached : Holds old (RewriteTrack.support x ∪ RewriteTrack.support y))
    (unchanged : ∀ label ∉ changed, old label → updated label)
    (rechecked : Holds updated (fresh (RewriteTrack.support x ∪ RewriteTrack.support y) changed))
    (law : PMF (Context × (State × Bundle Value a))) :
    ∃ left : Holds updated p.needs, ∃ right : Holds updated q.needs,
      law.bind (fun past => (evaluate model.base p left past.2.1 past.2.2).map
        (fun next => (past, next))) =
      law.bind (fun past => (evaluate model.base q right past.2.1 past.2.2).map
        (fun next => (past, next))) :=
  cell_repaired_joint (checked model) (generate x y) changed
    (by rw [generate_support]; exact cached) unchanged
    (by rw [generate_support]; exact rechecked) law

end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput
