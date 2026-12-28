module

public import Foundation.Machine.TruncatedExecution

/-!
# Adaptive sampling with failure on timeout

Failure stops further calls. The state may include the entire transcript,
a query counter, and control information determining the next distribution.
-/

@[expose] public section

namespace Machine.TruncatedExecution

open Foundation.Probability
open scoped ENNReal
variable {S : Type*}

/-- A history reachable under a specified transition kernel. -/
inductive Reachable (step : S → PMF S) (start : S) : S → Prop
  | initial : Reachable step start start
  | next {s t : S} : Reachable step start s → t ∈ (step s).support → Reachable step start t

noncomputable def calls (step : S → PMF (Option S)) : Nat → S → PMF (Option S)
  | 0, s => PMF.pure (some s)
  | n + 1, s => (step s).bind fun
      | none => PMF.pure none
      | some t => calls step n t

noncomputable def idealCalls (step : S → PMF S) : Nat → S → PMF S
  | 0, s => PMF.pure s
  | n + 1, s => (step s).bind (idealCalls step n)

/-- No condition on unreachable histories and no independence hypothesis. -/
theorem adaptive (step : S → PMF (Option S)) (ideal : S → PMF S)
    (start : S) (ε : ℝ≥0∞)
    (each : ∀ s, Reachable ideal start s →
      Agrees (step s) (ideal s) ∧ step s none ≤ ε)
    (n : Nat) (s : S) (hs : Reachable ideal start s) :
    Agrees (calls step n s) (idealCalls ideal n s) ∧
      calls step n s none ≤ (n : ℝ≥0∞) * ε := by
  induction n generalizing s with
  | zero =>
    rw [calls, idealCalls]
    exact ⟨RelLift.pure (.inr rfl), by simp⟩
  | succ n ih =>
    obtain ⟨hc, hb⟩ := each s hs
    rw [calls, idealCalls]
    constructor
    · apply RelLift.bind hc
      rintro o _ t ht (rfl | rfl)
      · exact Agrees.failure _
      · exact (ih t (.next hs ht)).1
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm,
        ← PMF.toOuterMeasure_apply_singleton]
      have he : eventProb (step s) (· = none) ≤ ε := by
        exact (PMF.toOuterMeasure_apply_singleton _ _).le.trans hb
      refine le_trans ?_ (add_le_add_left he _)
      apply eventProb_bind_le_bad_add _ _ (· = none) (· = none)
      intro o ho hn
      cases o with
      | none => exact (hn rfl).elim
      | some t =>
        exact (PMF.toOuterMeasure_apply_singleton _ _).le.trans
          (ih t (.next hs (hc.support ho))).2

theorem adaptive_observers (step : S → PMF (Option S)) (ideal : S → PMF S)
    (start : S) (ε : ℝ≥0∞)
    (each : ∀ s, Reachable ideal start s →
      Agrees (step s) (ideal s) ∧ step s none ≤ ε)
    (n : Nat) :
    ObserverBound (fun _ => True) (calls step n start)
      ((idealCalls ideal n start).map some) ((n : ℝ≥0∞) * ε) := by
  obtain ⟨ha, hb⟩ := adaptive step ideal start ε each n start .initial
  exact fun D hD => (ha.observers D hD).trans hb

theorem map_failure {α β : Type*} (p : PMF (Option α)) (f : α → β) :
    (p.map (Option.map f)) none = p none := by
  classical
  rw [PMF.map_apply, tsum_eq_single none]
  · simp
  · intro x hx
    cases x with
    | none => exact (hx rfl).elim
    | some => simp

end Machine.TruncatedExecution
