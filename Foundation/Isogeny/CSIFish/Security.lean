module

public import Foundation.Isogeny.CSIFish.Game
public import Foundation.Isogeny.CSIFish.Simulation
public import Foundation.Isogeny.CSIFish.Soundness

/-!
# ROM security of the simple CSI-FiSh variant

The computational premise is the ordinary single-batch twisted MT-GAIP
experiment on the public curves. No signing oracle, secret, transcript or
auxiliary hint is provided by this experiment.
-/

@[expose] public section

namespace CSIFish.Suite

open Foundation.Probability FiatShamir
open scoped ENNReal
noncomputable section

variable (P : Suite) {M : Type}

/-- Relation game interface. -/
abbrev Solver := P.Key → PMF (Option P.Witness)

/-- Success probability for twisted MT-GAIP on a fresh public tuple. -/
def advantage (B : P.Solver) : ℝ≥0∞ :=
  mean (uniform P.Secret) fun a =>
    eventProb (B (P.publish a)) (fun o => ∃ w, o = some w ∧ P.relates (P.publish a) w)

/-- The game reduction sees just the public tuple. It simulates the
transcript bank, then uses the generic two-challenge experiment. -/
def reduction (A : P.Key → P.Attack M) (h q : Nat) : P.Solver :=
  fun x => (FiatShamir.Sigma.copies (P.simulate x) q).bind fun ts =>
    (P.protocol.passive (fun y => P.expand y (A y)) h (x, ts)).bind
      (P.protocol.pair P.sound x)

/-- Unit hints can be erased, together with the hidden key in the target game. -/
theorem advantage_eq (A : P.Key → P.Attack M) (h q : Nat) :
    P.advantage (P.reduction A h q) =
      P.protocol.relationAdv P.relates (fun _ => PMF.pure ()) q
        (P.protocol.solver P.sound (fun x _ => P.simulate x) (fun y => P.expand y (A y)) h) := by
  unfold FiatShamir.Sigma.relationAdv
  change _ = mean P.keygen _
  unfold keygen PMF.map
  erw [mean_bind]
  unfold advantage
  apply congrArg (mean (uniform P.Secret))
  funext a
  erw [mean_pure]
  unfold FiatShamir.Sigma.solver
  have e (x : P.Key) := P.protocol.batch (PMF.pure ()) (fun y _ => P.simulate y) x q
  simp only [PMF.pure_bind] at e
  erw [← PMF.bind_bind (FiatShamir.Sigma.copies (PMF.pure ()) q), e]
  rfl

/-- Passive verifier's acceptance probability. -/
def acceptance (A : P.Key → P.Attack M) (h q : Nat) : ℝ≥0∞ :=
  winProb ((P.protocol.real q).bind
    (P.protocol.observer (fun x => P.expand x (A x)) h))

/-- Perfect simulation removes the distinguishing term entirely. -/
theorem square (A : P.Key → P.Attack M) (h q : Nat) :
    P.acceptance A h q ^ 2 ≤ P.advantage (P.reduction A h q) +
      (((P.keys * 2 + 1) ^ P.rounds : Nat) : ℝ≥0∞)⁻¹ := by
  have e := P.protocol.hinted_sq P.sound (fun _ => PMF.pure ()) (fun x _ => P.simulate x)
    (fun y => P.expand y (A y)) h q
  rw [FiatShamir.Sigma.hinted, P.batch, ← P.advantage_eq, P.challenge_error] at e
  exact e

/-- Loss from guessing the target position and programming signing requests. -/
theorem forgery (A : P.Key → P.Attack M) (h q : Nat)
    (budget : ∀ x, P.Bounded (A x) h q) :
    winProb (P.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * P.acceptance A h q +
      q * (((h + q : Nat) : ℝ≥0∞) * ((Fintype.card P.G ^ P.rounds : Nat) : ℝ≥0∞)⁻¹) := by
  rw [P.game_eq]
  exact P.protocol.forgery_le _ h q (fun x => P.bounded x (A x) h q (budget x)) P.spread

/-- End-to-end finite bound in terms of the twisted MT-GAIP advantage,
the size of the signed alphabet and the class number. -/
theorem bound (A : P.Key → P.Attack M) (h q : Nat) {η : ℝ≥0∞}
    (budget : ∀ x, P.Bounded (A x) h q)
    (hard : P.advantage (P.reduction A h q) +
      (((P.keys * 2 + 1) ^ P.rounds : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb (P.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * η +
      q * (((h + q : Nat) : ℝ≥0∞) * ((Fintype.card P.G ^ P.rounds : Nat) : ℝ≥0∞)⁻¹) := by
  have small : P.acceptance A h q ≤ η := by
    apply le_of_not_gt
    intro e
    exact ((ENNReal.pow_lt_pow_left_iff (n := 2) (by decide)).mpr e).not_ge
      ((P.square A h q).trans hard)
  exact (P.forgery A h q budget).trans (add_le_add (mul_le_mul_right small _) le_rfl)

end
end CSIFish.Suite
