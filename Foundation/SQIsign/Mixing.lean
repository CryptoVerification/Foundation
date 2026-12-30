module

public import Foundation.SQIsign.Hints
public import Foundation.Crypto.Semantics.Probability.ObserverBound

/-!
# Commitment mixing in the simulation-hint proof
-/

@[expose] public section

namespace SQIsign

open Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {X : Type} {δ : ℝ≥0∞}

/-- Total variation expressed by testing against all randomized predicates. -/
abbrev Close (p q : PMF X) (ε : ℝ≥0∞) := ObserverBound (fun _ => True) p q ε

private theorem mix (μ : PMF X) (p q : X → PMF Bool)
    (h : ∀ x, probabilityGap (winProb (p x)) (winProb (q x)) ≤ δ) :
    probabilityGap (winProb (μ.bind p)) (winProb (μ.bind q)) ≤ δ := by
  simp only [probabilityGap, max_le_iff, tsub_le_iff_left] at h ⊢
  rw [win_bind, win_bind]
  exact ⟨mean_le_loss μ (fun x _ => (h x).1), mean_le_loss μ (fun x _ => (h x).2)⟩

/-- Switching the commitment law in an entire batch costs at most q times
the one-sample distance, including for tests acting jointly on the batch. -/
theorem Close.copies {p q : PMF X} (h : Close p q δ) (n : Nat) :
    Close (FiatShamir.Sigma.copies p n) (FiatShamir.Sigma.copies q n) (n * δ) := by
  induction n with
  | zero => simpa [FiatShamir.Sigma.copies] using
      ObserverBound.of_eq (fun _ => True) (left := PMF.pure ([] : List X)) rfl
  | succ n ih =>
    intro D _
    let step (μ : PMF X) (x : X) :=
      (FiatShamir.Sigma.copies μ n).bind fun xs => D (x :: xs)
    simp only [observerGap, FiatShamir.Sigma.copies, PMF.bind_bind, PMF.pure_bind,
      Nat.cast_succ, add_mul, one_mul]
    apply (probabilityGap.triangle _ (winProb (p.bind (step q))) _).trans
    exact add_le_add (mix p (step p) (step q) fun x => ih (fun xs => D (x :: xs)) trivial)
      (h (step q) trivial)

/-- Every point mass is controlled by the stationary mass plus mixing error. -/
theorem Close.point {p q : PMF X} (h : Close p q δ) (a : X) :
    eventProb p (· = a) ≤ eventProb q (· = a) + δ := by
  let test (x : X) := PMF.pure (decide (x = a))
  have eq (μ : PMF X) : winProb (μ.bind test) = eventProb μ (· = a) := by
    rw [win_bind, ← mean_indicator]
    simp [test, winProb, eventProb_pure]
  rw [← eq, ← eq]
  exact tsub_le_iff_left.mp ((le_max_left _ _).trans (h test trivial))

namespace Geometry

variable {S : Suite} (G : Geometry S)

/-- Replace just the commitment marginal. All other draws, including failures,
are transported by the same kernel. -/
theorem hint_close (μ : PMF S.Curve) (hc : Close μ G.stationary δ) (x : S.Key) :
    Close (G.hints μ x) (G.hsim x) δ := by
  intro D _
  simp only [observerGap, hsim, hints, PMF.bind_bind]
  apply mix
  intro c
  exact hc (fun b => (G.complete x c b).bind D) trivial

/-- Lift the one-draw estimate to the real key law and q independently simulated
transcripts. The observer may correlate its decision across the whole batch. -/
theorem simulation_gap (μ : PMF S.Curve) (hc : Close μ G.stationary δ)
    (sim : S.protocol.Simulator G.Hint) (q : Nat) (D : S.protocol.View → PMF Bool) :
    observerGap (S.protocol.simulated (G.hints μ) sim q)
      (S.protocol.simulated G.hsim sim q) D ≤ q * δ := by
  simp only [observerGap, FiatShamir.Sigma.simulated, PMF.bind_bind, PMF.pure_bind]
  apply mix
  intro k
  have step : Close ((G.hints μ k.1).bind (sim k.1)) ((G.hsim k.1).bind (sim k.1)) δ :=
    (G.hint_close μ hc k.1).bind _ (fun _ _ => trivial)
  exact step.copies q (fun ts => D (k.1, ts)) trivial

/-- The remaining discrepancy at the actual commitment law is a separate
backend obligation. This lemma proves the statistical term in Lemma 8.1.3. -/
theorem gap (μ : PMF S.Curve) (hc : Close μ G.stationary δ)
    (sim : S.protocol.Simulator G.Hint) (q : Nat) (D : S.protocol.View → PMF Bool) :
    S.protocol.gap G.hsim sim q D ≤
      S.protocol.gap (G.hints μ) sim q D + q * δ :=
  (probabilityGap.triangle _ _ _).trans (add_le_add le_rfl (G.simulation_gap μ hc sim q D))

/-- A commitment marginal independent of the generated key suffices for the
pointwise entropy requirement of the signing simulation. -/
theorem spread (μ : PMF S.Curve) (hc : Close μ G.stationary δ)
    (law : ∀ k ∈ S.keygen.support, (S.commit k.1 k.2).map Prod.fst = μ)
    {ρ : ℝ≥0∞} (mass : ∀ a, eventProb G.stationary (· = a) ≤ ρ) :
    S.protocol.Spread (ρ + δ) := by
  intro k hk a
  have e := eventProb_map (S.commit k.1 k.2) Prod.fst (· = a)
  rw [law k hk] at e
  exact e.symm.le.trans ((hc.point a).trans (add_le_add (mass a) le_rfl))

end Geometry
end
end SQIsign
