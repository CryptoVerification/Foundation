module

public import Foundation.FiatShamir

/-!
# Erasing an oracle assignment at a hidden rejected commitment

A failed signing attempt used a real hash request. The continuation may
still hit its address. A comparison with a table agreeing everywhere else
bounds this cost by the query budget times the maximum address mass.
-/

@[expose] public section

namespace SeaSign

open Foundation.Probability FiatShamir CryptoOracle.RandomOracle
open scoped Classical ENNReal
noncomputable section

variable {I C : Type} [DecidableEq I] [Fintype C] [Nonempty C]

/-- Expected number of visits to a fixed address, with the original table. -/
def visits : Query I C Bool → Table I C → I → ℝ≥0∞
  | .done _, _, _ => 0
  | .draw μ k, t, i => mean μ fun y => visits (k y) t i
  | .ask j k, t, i =>
    (if i = j then 1 else 0) + mean (oracle t j) fun z => visits (k z.2) z.1 i

private theorem mean_comm {X Y : Type} (μ : PMF X) (ν : PMF Y) (f : X → Y → ℝ≥0∞) :
    (mean μ fun x => mean ν (f x)) = mean ν fun y => mean μ fun x => f x y := by
  simp only [mean, Kernel.wp, Kernel.state, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

/-- The hidden point is independent of the continuation's coins. The
continuation may depend on the whole table and previous signed messages. -/
theorem visits_le {X : Type} (μ : PMF X) (address : X → I) {δ : ℝ≥0∞}
    (light : ∀ i, eventProb μ (fun x => address x = i) ≤ δ)
    (p : Query I C Bool) (t : Table I C) (n : Nat) (bound : p.Bounded n) :
    mean μ (fun x => visits p t (address x)) ≤ n * δ := by
  induction p generalizing t n with
  | done => simp [visits]
  | draw ν k ih =>
    simp only [visits]
    rw [mean_comm]
    exact (mean_mono _ fun y => ih y _ n (bound y)).trans (mean_const _ _).le
  | ask j k ih =>
    rw [Query.Bounded] at bound
    cases n with
    | zero => omega
    | succ n =>
      simp only [visits, mean_add]
      have e : mean μ (fun x => if address x = j then 1 else 0) =
          eventProb μ (fun x => address x = j) := by
        rw [← mean_indicator]
        apply congrArg (mean μ)
        funext x
        split_ifs <;> rfl
      rw [e, mean_comm, Nat.cast_succ, add_mul, one_mul, add_comm (_ * δ)]
      exact add_le_add (light j) ((mean_mono (oracle t j) fun z => ih z.2 z.1 n
        (bound.2 z.2)).trans (mean_const _ _).le)

omit [Fintype C] [Nonempty C] in
private theorem keep (i j : I) (c : C) (t u : Table I C)
    (same : ∀ l, l ≠ i → u.lookup l = t.lookup l) :
    ∀ l, l ≠ i → ((j, c) :: u).lookup l = ((j, c) :: t).lookup l := by
  intro l h
  simp [List.lookup_cons, same l h]

/-- A one-sided hybrid inequality. It holds for arbitrary values stored at
the exceptional address, even values correlated with the rejection event. -/
theorem erase (p : Query I C Bool) (t u : Table I C) (i : I)
    (same : ∀ l, l ≠ i → u.lookup l = t.lookup l) :
    winProb (ROM.run p u) ≤ winProb (ROM.run p t) + visits p t i := by
  induction p generalizing t u with
  | done => simp [visits, ROM.run]
  | draw μ k ih =>
    simp only [visits, ROM.run, win_bind, ← mean_add]
    exact mean_mono μ fun y => ih y t u same
  | ask j k ih =>
    rw [visits]
    by_cases h : i = j
    · rw [if_pos h]
      exact (eventProb_le_one _ _).trans (le_self_add.trans le_add_self)
    rw [if_neg h, zero_add, ROM.run, ROM.run]
    have sj := same j (Ne.symm h)
    cases hj : t.lookup j with
    | some c =>
      simp only [known u j c (sj.trans hj), known t j c hj, PMF.pure_bind, mean_pure]
      exact ih c _ _ same
    | none =>
      simp only [fresh u j (sj.trans hj), fresh t j hj, Function.comp_def,
        win_bind, PMF.map, mean_bind, mean_pure, ← mean_add]
      exact mean_mono _ fun c => ih c _ _ (keep i j c t u same)

end
end SeaSign
