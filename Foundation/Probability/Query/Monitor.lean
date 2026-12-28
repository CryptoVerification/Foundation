module

public import Foundation.Probability.Boolean
public import Foundation.Probability.Query

/-!
# Comparing adaptive games up to the first exceptional request

A monitor saves a witness and stops at the first flagged request. Two executions can differ
there by at most one. On unflagged paths the remaining cost is charged to their continuations.
This form composes across game phases and lets a reduction use the witness directly.
-/

@[expose] public section

namespace Foundation.Probability

variable {Q R X W : Type}

namespace Query

/-- Return the first witness on the left, or the ordinary result on the right. -/
noncomputable def monitor (p : Query Q R X) (answer : Q → R) (flag : Q → Option W) :
    PMF (W ⊕ X) :=
  match p with
  | .done x => PMF.pure (.inr x)
  | .ask q k =>
    match flag q with
    | some w => PMF.pure (.inl w)
    | none => (k (answer q)).monitor answer flag
  | .draw law k => law.bind fun x => (k x).monitor answer flag

/-- The monitored game pays for all changes in success probability. A detected witness must
succeed in the cost game. Each unflagged result only incurs the cost of the remaining game. -/
theorem gap_le_monitor (p : Query Q R X) (real ideal : Q → R) (flag : Q → Option W)
    (l r : X → PMF Bool) (cost : W ⊕ X → PMF Bool)
    (agree : ∀ q, flag q = none → real q = ideal q)
    (hit : ∀ q w, flag q = some w → cost (.inl w) = PMF.pure true)
    (tail : ∀ x, probabilityGap (winProb (l x)) (winProb (r x)) ≤ winProb (cost (.inr x))) :
    probabilityGap (winProb ((p.run real).bind l)) (winProb ((p.run ideal).bind r)) ≤
      winProb ((p.monitor ideal flag).bind cost) := by
  induction p with
  | done x => simpa only [run, monitor, PMF.pure_bind] using tail x
  | ask q k ih =>
    cases h : flag q with
    | none => simpa only [run, monitor, h, agree q h] using ih (ideal q)
    | some w =>
      rw [monitor, h, PMF.pure_bind, hit q w h, winProb_true]
      exact winProb_gap_le_one _ _
  | draw law k ih =>
    simp only [run, monitor, PMF.bind_bind]
    exact winProb_gap_bind law _ _ _ ih

end Query

end Foundation.Probability
