module

public import Foundation.Isogeny.SeaSign.Programming

/-!
# Adaptive transfer to passive identification

Every attempted signature is charged at most the sum of past assignments
and remaining queries. Accepting and rejecting branches use the same cap.
-/

@[expose] public section

namespace SeaSign.Suite

open Foundation.Probability FiatShamir CryptoOracle.RandomOracle
open scoped Classical ENNReal FiatShamir.Sigma
noncomputable section

variable (P : Suite) {M : Type} {δ : ℝ≥0∞}

private theorem grows (t : P.protocol.Cache M) (i : P.protocol.Address M)
    (z : P.protocol.Cache M × P.protocol.Challenge) (hz : z ∈ (oracle t i).support) :
    z.1.length ≤ t.length + 1 := by
  cases ht : t.lookup i with
  | none =>
    rw [fresh t i ht, PMF.mem_support_map_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp
  | some c =>
    rw [known t i c ht, PMF.mem_support_pure_iff] at hz
    simp [hz]

private theorem submitted (a : P.Secret) (m : M) (σ : P.Signature)
    (t : P.protocol.Cache M) (log : List M) (b : Nat) :
    winProb (ROM.run (P.play a (.submit m σ) log) t) ≤
      P.replay (P.publish a) (.submit m σ) t log b := by
  simp only [play, replay, Bank.win, expand, FiatShamir.Sigma.replay, PMF.bind_const]
  by_cases h : m ∈ log
  · simp [h, ROM.run]
  simp only [h, ↓reduceIte, verify, ROM.run, win_bind, eventProb_bind_eq]
  apply ENNReal.tsum_le_tsum
  intro z
  apply mul_le_mul_right
  simp only [FiatShamir.Sigma.finish, h, ↓reduceIte, winProb, eventProb_pure]
  by_cases eq : σ.2 = z.2 <;> simp [protocol, check, eq]

/-- Simulator comparison on an arbitrary reachable or initial state.
The spare transcript count b accommodates the branch that consumes none. -/
theorem programming (spread : P.Spread δ) (a : P.Secret) (p : P.Attack M)
    (t : P.protocol.Cache M) (log : List M) (h q b cap : Nat)
    (budget : P.Bounded p h q) (enough : q ≤ b) (size : t.length + h + q ≤ cap) :
    winProb (ROM.run (P.play a p log) t) ≤
      P.replay (P.publish a) p t log b + q * (cap * δ) := by
  induction p generalizing t log h q b with
  | submit m σ => exact (P.submitted a m σ t log b).trans le_self_add
  | draw μ k ih =>
    erw [play, ROM.run, win_bind, replay, expand, Bank.draw]
    apply mean_le_loss
    exact fun y _ => ih y t log h q b (budget y) enough size
  | hash i k ih =>
    rw [Bounded] at budget
    erw [play, ROM.run, win_bind, replay, expand, Bank.hash]
    apply mean_le_loss
    intro z hz
    have := P.grows t i z hz
    exact ih z.2 z.1 log (h - 1) q b (budget.2 _) enough (by omega)
  | sign m k ih =>
    rw [Bounded] at budget
    cases q with
    | zero => omega
    | succ q =>
      cases b with
      | zero => omega
      | succ b =>
        rw [Nat.cast_succ, add_mul, one_mul]
        refine P.attempt a m k t log b _ ?_ spread (h + q + 1) cap
          (P.calls a _ _ h q _ (budget.2 none) le_rfl) (by omega)
        constructor
        · exact ih none t log h q (b + 1) (budget.2 none) (by omega) (by omega)
        · intro σ i c
          exact ih (some σ) ((i, c) :: t) (m :: log) h q b (budget.2 _)
            (by omega) (by simp only [List.length_cons]; omega)

private theorem select_slot (h : Nat) (f : Fin (h + 1) → ℝ≥0∞) :
    ((h + 1 : Nat) : ℝ≥0∞) * mean (uniform (Fin (h + 1))) f = ∑ i, f i := by
  simp only [mean, Kernel.wp, Kernel.state, uniform, PMF.uniformOfFintype_apply,
    Fintype.card_fin, tsum_fintype, Finset.mul_sum, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero h))
      (ENNReal.natCast_ne_top _), one_mul]

private theorem scale {Y : Type} (μ : PMF Y) (f : Y → ℝ≥0∞) (b : ℝ≥0∞) :
    b * mean μ f = mean μ (fun y => b * f y) := by
  simp only [mean, Kernel.wp, Kernel.state, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

/-- Acceptance probability in the passive experiment, simulated without a secret. -/
def passive (A : P.Curve → P.Attack M) (h q : Nat) :=
  P.protocol.hinted (fun _ => PMF.pure ()) (fun x _ => P.simulate x)
    (fun x => P.expand x (A x)) h q

/-- The standard h+1 guessing loss applies even when the forger retries
adaptively. Here q is the number of attempts, including failures. -/
theorem transfer (A : P.Curve → P.Attack M) (h q : Nat)
    (budget : ∀ x, P.Bounded (A x) h q) (spread : P.Spread δ) :
    winProb (P.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * winProb (P.passive A h q) +
      q * (((h + q : Nat) : ℝ≥0∞) * δ) := by
  unfold game passive FiatShamir.Sigma.hinted FiatShamir.Sigma.simulated
  change _ ≤ _ * winProb ((P.keygen.bind _).bind _) + _
  unfold keygen
  erw [PMF.bind_map, PMF.bind_bind, win_bind, win_bind, scale]
  apply mean_le_loss
  intro a _
  refine (P.programming spread a (A (P.publish a)) [] [] h q q (h + q)
    (budget _) le_rfl (by simp)).trans ?_
  apply add_le_add _ le_rfl
  simp only [PMF.pure_bind]
  erw [win_bind, scale, mean_bind]
  simp only [mean_pure]
  erw [replay, Bank.win, eventProb_bind_eq]
  refine mean_mono _ ?_
  intro ts
  simp only [FiatShamir.Sigma.observer, FiatShamir.Sigma.passive, PMF.bind_bind]
  rw [win_bind, select_slot]
  have e : (fun o : P.protocol.Result M => o.isSome = true) = P.protocol.newAt [] := by
    funext o
    cases o <;> simp [FiatShamir.Sigma.newAt]
  rw [e]
  exact P.protocol.slots _ _ _ _ ts h q (P.bounded _ _ h q q (budget _) le_rfl)

end
end SeaSign.Suite
