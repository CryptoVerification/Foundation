module

public import Foundation.Symmetric.RandomFunctionMAC.Queries

meta import Foundation.Symmetric.RandomFunctionMAC.Queries

/-!
# A schedule certificate for a chosen-message MAC game

The same chosen-message forgery claim in the shared and literal formats.
The numerical examples count certificate structure, not kernel time or bytes.
-/

@[expose] public section

namespace Foundation.Symmetric.RandomFunctionMACSchedules.Examples

open Foundation.Probability Foundation.Logic.Polygraph.ScheduleCertificate CryptoOracle
open ThreeQueries
open scoped ENNReal

theorem forgery_bound : ∀ schedule : Schedule 8,
    eventProb (scheduledGame attack schedule) (· = true) ≤ (256 : ℝ≥0∞)⁻¹ := by
  simpa using all_schedules_secure attack

/-- An actual literal certificate for the very same security proposition.
It is a mathematical enumeration, not used to prove `forgery_bound`. -/
noncomputable def explicit : ExplicitCertificate 8 (fun schedule =>
    eventProb (scheduledGame attack schedule) (· = true) ≤ (256 : ℝ≥0∞)⁻¹) :=
  enumerate forgery_bound

theorem explicit_rows : explicit.rows.length = 40320 := by
  change (Finset.univ : Finset (Schedule 8)).toList.length = _
  simp [schedule_count, Nat.factorial]

theorem explicit_nodes : explicit.size = 362880 := by
  exact enumerate_size forgery_bound

theorem shared_slots : sharedSize 8 = 81 := by
  rw [shared_size]
  decide

theorem strict_separation : sharedSize 8 < explicit.size :=
  smaller_than_enumeration (by omega) explicit

/-- The keyed construction also has a concrete reduction bound. A PRF bound
epsilon for this four-query distinguisher gives epsilon + 1/256 for forgery. -/
theorem keyed_forgery_bound {Key : Type} (keys : PMF Key)
    (evaluate : Key → Fin 8 → Fin 256) (epsilon : ℝ≥0∞)
    (prf : eventProb (familyExperiment keys evaluate (checkedAttack [] attack)) (· = true) ≤
      eventProb (idealExperiment (checkedAttack [] attack)) (· = true) + epsilon) :
    eventProb (keyedGame keys evaluate attack) (· = true) ≤ epsilon + (256 : ℝ≥0∞)⁻¹ := by
  simpa using keyed_secure keys evaluate attack epsilon prf

/-- info: [(4, 24, 120, 25), (8, 40320, 362880, 81), (12, 479001600, 6227020800, 169)] -/
#guard_msgs in
#eval [4, 8, 12].map fun n =>
  (n, n.factorial, (n + 1) * n.factorial, (n + 1) ^ 2)

/- This check really constructs all listed paths, rather than evaluating
the factorial formula. The generic proofs above never run this enumeration.
-/
/-- info: [(4, 24, 120, 25), (8, 40320, 362880, 81)] -/
#guard_msgs in
#eval [4, 8].map fun n =>
  let rows := (List.finRange n).permutations
  (n, rows.length, (rows.map (fun row => row.length + 1)).sum, (n + 1) ^ 2)

end Foundation.Symmetric.RandomFunctionMACSchedules.Examples
