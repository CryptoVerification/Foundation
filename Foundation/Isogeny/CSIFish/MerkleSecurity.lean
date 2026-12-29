module

public import Foundation.Isogeny.CSIFish.MerkleGame
public import Foundation.Isogeny.CSIFish.Asymptotic

/-!
# Security of the Merkle variant

The additional computational assumption is collision resistance under a
fresh public seed. The collision finder simulates the entire signing game,
including the random oracle, without any external signature oracle.
-/

@[expose] public section

namespace CSIFish.Merkle.Config

open Foundation.Probability FiatShamir Filter
open scoped Classical ENNReal
noncomputable section

variable {P : Suite} (T : Config P) {M : Type}

private theorem bridge {X Y : Type} (μ : PMF X) (a b : X → PMF Bool) (c : X → PMF Y)
    (event : Y → Prop)
    (bound : ∀ x, winProb (a x) ≤ winProb (b x) + eventProb (c x) event) :
    winProb (μ.bind a) ≤ winProb (μ.bind b) + eventProb (μ.bind c) event := by
  rw [win_bind, win_bind, eventProb_bind_eq]
  exact (mean_mono μ bound).trans (mean_add _ _ _).le

/-- Pointwise comparison, propagated through arbitrary adaptive histories. -/
theorem compare_run (s : T.Seed) (x : P.Key)
    (p : Query (P.protocol.Address M) P.protocol.Challenge (Option (M × T.Signature)))
    (t : P.protocol.Cache M) :
    winProb (ROM.run (p.bind (T.finish s (T.digest s x))) t) ≤
      winProb (ROM.run (p.bind (T.simple x)) t) +
      eventProb (ROM.run (p.bind (T.detect s x)) t) (T.collides s) := by
  induction p generalizing t with
  | done o =>
    rcases o with _ | ⟨m, σ⟩
    · simp [Query.bind, finish, ROM.run]
    simp only [Query.bind, finish, simple, detect, verify]
    split
    · next ok =>
      rcases T.binding_or_equal s x σ ok with eq | ⟨z, hz, hc⟩
      · rw [eq]
        exact le_self_add
      · rw [ROM.run, hz, eventProb_pure, if_pos (show T.collides s (some z) from ⟨z, rfl, hc⟩)]
        exact (eventProb_le_one _ _).trans le_add_self
    · simp [ROM.run]
  | draw μ k ih =>
    simp only [Query.bind, ROM.run]
    exact bridge _ _ _ _ _ fun y => ih y t
  | ask i k ih =>
    simp only [Query.bind, ROM.run]
    exact bridge _ _ _ _ _ fun z => ih z.2 z.1

/-- One adaptive interaction suffices for both bounds. -/
theorem transfer (A : T.Forger M) :
    winProb (T.game A) ≤ winProb (P.game (T.expand A)) + T.collisionAdv (T.finder A) := by
  unfold Suite.game game collisionAdv finder
  simp only [expand, Suite.play, ROM.run]
  rw [PMF.bind_comm P.keygen, win_bind, win_bind, ← mean_add]
  apply mean_mono
  intro s
  simp only [Suite.keygen, PMF.bind_map, Function.comp_def]
  apply bridge
  intro a
  simpa only [T.strip_eq] using
    T.compare_run s (P.publish a) (T.play s a (A s (T.digest s (P.publish a))) []) []

/-- Quantitative EUF-CMA for the root-only public key. -/
theorem bound (A : T.Forger M) (h q : Nat) {η : ℝ≥0∞}
    (budget : ∀ s r, T.Bounded (A s r) h q)
    (hard : P.advantage (P.reduction (T.expand A) h q) +
      (((P.keys * 2 + 1) ^ P.rounds : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb (T.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * η +
      q * (((h + q : Nat) : ℝ≥0∞) * ((Fintype.card P.G ^ P.rounds : Nat) : ℝ≥0∞)⁻¹) +
      T.collisionAdv (T.finder A) :=
  (T.transfer A).trans (add_le_add (P.bound _ h q (T.bounded A h q budget) hard) le_rfl)

end

variable {S : Nat → Suite} (T : ∀ n, Config (S n))

/-- Computational collision resistance of the independent Merkle hash family. -/
def Resistant (allowed : (∀ n, (T n).Finder) → Prop) : Prop :=
  ∀ B, allowed B → Negligible (fun n => (T n).collisionAdv (B n))

/-- The two computational assumptions concern distinct, independently
specified games on the public tuple and the hash seed, respectively. -/
theorem secure {M : Nat → Type} (A : ∀ n, (T n).Forger (M n)) {h q : Nat → Nat}
    (hash : PolynomiallyBounded h) (sign : PolynomiallyBounded q)
    (budget : ∀ n s r, (T n).Bounded (A n s r) (h n) (q n))
    (challenge : ∀ᶠ n in atTop, 2 ^ n ≤ ((S n).keys * 2 + 1) ^ (S n).rounds)
    (entropy : ∀ᶠ n in atTop, 2 ^ n ≤ Fintype.card (S n).G ^ (S n).rounds)
    {allowed : (∀ n, (S n).Solver) → Prop} (hard : Hard S allowed)
    (closed : allowed (fun n => (S n).reduction ((T n).expand (A n)) (h n) (q n)))
    {hashClass : (∀ n, (T n).Finder) → Prop} (resistant : Resistant T hashClass)
    (finderAllowed : hashClass (fun n => (T n).finder (A n))) :
    Negligible (fun n => winProb ((T n).game (A n))) := by
  have simple := CSIFish.secure S (fun n => (T n).expand (A n)) hash sign
    (fun n => (T n).bounded (A n) (h n) (q n) (budget n)) challenge entropy hard closed
  exact Negligible.mono (fun n => (T n).transfer (A n)) (simple.add (resistant _ finderAllowed))

end CSIFish.Merkle.Config
