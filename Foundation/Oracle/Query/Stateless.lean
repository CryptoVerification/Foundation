module

public import Foundation.Oracle.Program
public import Foundation.Probability.Query

/-!
# Fair-coin programs in stateless games

A program for the stateful interpreter also describes a query tree. When the oracle is a
deterministic function, erasing the trace gives exactly the tree interpreter's result.
The same pathwise query budgets apply in either representation.
-/

@[expose] public section

namespace CryptoOracle.Program

open Foundation.Probability

variable {Q R X : Type}

/-- Embed adaptive fair-coin programs into the interface for deterministic oracles. -/
noncomputable def toQuery : Program Q R X → Query Q R X
  | .done x => .done x
  | .query q k => .ask q fun r => (k r).toQuery
  | .coin k => .draw sampleBit fun b => (k b).toQuery

/-- Interpreting the translated tree preserves the law of the result. -/
theorem run_toQuery (p : Program Q R X) (answer : Q → R) :
    p.toQuery.run answer =
      (p.run (fun _ q => PMF.pure ((), answer q)) ()).map Outcome.result := by
  induction p with
  | done => simp [toQuery, Query.run, run, PMF.pure_map]
  | query _ _ ih =>
    simp only [toQuery, Query.run, run, PMF.pure_bind, PMF.map_comp, Function.comp_def, ih]
  | coin _ ih => simp [toQuery, Query.run, run, PMF.map_bind, ih]

/-- The two syntactic query certificates have the same meaning, including at zero. -/
@[simp] theorem bounded_toQuery_iff (p : Program Q R X) (n : Nat) :
    p.toQuery.Bounded n ↔ p.BoundedQueries n := by
  constructor
  · induction p generalizing n with
    | done x => exact fun _ => .done x n
    | query q k ih =>
      cases n with
      | zero => simp [toQuery, Query.Bounded]
      | succ n => exact fun h => .query q k n (fun r => ih r n (h.2 r))
    | coin k ih => exact fun h => .coin k n (fun b => ih b n (h b))
  · intro h
    induction h with
    | done => trivial
    | query _ _ _ _ ih => exact ⟨Nat.succ_pos _, ih⟩
    | coin _ _ _ ih => exact ih

end CryptoOracle.Program
