module

public import Foundation.Probability.Query
public import Foundation.Oracle.RandomOracle.Finite
public import Foundation.Crypto.Logic.Polygraph.ExperimentSyntax

/-!
# Classical random oracles for adaptive queries with private PMF draws
-/

@[expose] public section

namespace FiatShamir.ROM

open Foundation.Probability CryptoOracle.RandomOracle CryptoLogic.Polygraph.Experiment
noncomputable section

variable {I C X Y : Type} [DecidableEq I] [Fintype C] [Nonempty C]

/-- A persistent cache shared by every participant in the query tree. -/
def run : Query I C X → Table I C → PMF X
  | .done x, _ => PMF.pure x
  | .draw μ k, t => μ.bind fun y => run (k y) t
  | .ask i k, t => (oracle t i).bind fun r => run (k r.2) r.1

/-- On finite domains the same experiment can sample a single function up front. -/
theorem eager_lazy [Fintype I] (p : Query I C X) (t : Table I C) :
    (uniform (I → C)).bind (fun f => p.run (complete t f)) = run p t := by
  induction p generalizing t with
  | done => simp [run, Query.run, PMF.bind_const]
  | draw μ k ih =>
    simp only [Query.run, run]
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind μ) (funext fun y => ih y t)
  | ask i k ih =>
    cases ht : t.lookup i with
    | some c =>
      have e : ∀ f, complete t f i = c := fun f => by simp [complete, ht]
      simp only [Query.run, run, known t i c ht, PMF.pure_bind, e, ih]
    | none =>
      have e : ∀ f, complete t f i = f i := fun f => by simp [complete, ht]
      simp only [Query.run, run, fresh t i ht, PMF.bind_map, Function.comp_def, e]
      simp_rw [← complete_cons_same t _ i ht]
      rw [uniform_function_fresh i (fun y f => (k y).run (complete ((i, y) :: t) f))
        (by intro f y; rw [complete_update_cached])]
      exact congrArg (PMF.bind _) (funext fun y => ih y ((i, y) :: t))

/-- Reusable exact rewrite under any subsequent experiment. -/
def eagerStep [Fintype I] (p : Query I C X) (t : Table I C) (k : X → Program Y) :
    ExactStep (.bind (.sample ((uniform (I → C)).bind fun f => p.run (complete t f))) k)
      (.bind (.sample (run p t)) k) :=
  .bindFirst (.distribution (eager_lazy p t)) k

end
end FiatShamir.ROM
