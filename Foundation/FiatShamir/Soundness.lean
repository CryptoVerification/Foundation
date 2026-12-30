module

public import Foundation.FiatShamir.Reduction

/-!
# Two independent verifier challenges and the relation with hints

Only the first stage is shared. The two response computations use independent
coins. The simulation and the resulting witness algorithm see no original witness.
-/

@[expose] public section

namespace FiatShamir.Sigma

open Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable (S : Sigma) {W H M : Type} {R : S.Statement → W → Prop}

/-- One verifier trial, retaining the challenge even on failure. -/
def trial (k : S.Challenge → PMF (Option S.Response)) :
    PMF (S.Challenge × Option S.Response) :=
  (uniform S.Challenge).bind fun c => (k c).bind fun r => PMF.pure (c, r)

/-- Apply special soundness to two trials from one first-stage state. -/
def pair (ss : S.SpecialSoundness R) (x : S.Statement) : S.Plan → PMF (Option W)
  | none => PMF.pure none
  | some (a, k) =>
    (S.trial k).bind fun u => (S.trial k).bind fun v =>
      PMF.pure (u.2.bind fun r => v.2.bind fun s => ss.extract x a u.1 r v.1 s)

/-- Success in the target relation, with an explicit abort outcome. -/
def solves (R : S.Statement → W → Prop) (x : S.Statement) (o : Option W) : Prop :=
  ∃ w, o = some w ∧ R x w

private theorem repeat_challenge (k : S.Challenge → PMF (Option S.Response))
    (c : S.Challenge) : eventProb (S.trial k) (fun u => u.1 = c) = S.knowledgeError := by
  have e : (S.trial k).map Prod.fst = uniform S.Challenge := by
    simp [trial, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rw [← eventProb_map (S.trial k) Prod.fst (· = c), e, uniform_guess]
  rfl

private theorem twice {Y : Type} (μ : PMF Y) (P : Y → Prop) :
    eventProb μ P ^ 2 =
      eventProb (μ.bind fun u => μ.bind fun v => PMF.pure (u, v))
        (fun z => P z.1 ∧ P z.2) := by
  rw [sq, eventProb_bind_eq]
  change _ = mean μ _
  rw [← mean_indicator μ P]
  simp only [mean, Kernel.wp, Kernel.state, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left, eventProb_bind_eq, eventProb_pure]
  apply tsum_congr
  intro u
  apply tsum_congr
  intro v
  by_cases hu : P u <;> by_cases hv : P v <;> simp [hu, hv, mul_comm]

/-- For a fixed first stage, both trials accept except for the equal-challenge
term or a successful witness output. -/
theorem pair_bound (ss : S.SpecialSoundness R) (x : S.Statement) (p : S.Plan) :
    winProb (S.test x p) ^ 2 ≤
      eventProb (S.pair ss x p) (S.solves R x) + S.knowledgeError := by
  rcases p with _ | ⟨a, k⟩
  · simp [test]
  let μ := S.trial k
  let P := fun u : S.Challenge × Option S.Response => u.2.any (S.check x a u.1) = true
  let ν := μ.bind fun u => μ.bind fun v => PMF.pure (u, v)
  let E := fun z : (S.Challenge × Option S.Response) × (S.Challenge × Option S.Response) =>
    z.1.2.bind fun r => z.2.2.bind fun s => ss.extract x a z.1.1 r z.2.1 s
  have et : winProb (S.test x (some (a, k))) = eventProb μ P := by
    have e : S.test x (some (a, k)) =
        μ.map (fun u => u.2.any (S.check x a u.1)) := by
      simp [μ, test, trial, PMF.map_bind, PMF.pure_map]
    rw [e, winProb, eventProb_map]
  have ep : S.pair ss x (some (a, k)) = ν.map E := by
    simp [ν, μ, E, pair, PMF.map_bind, PMF.pure_map]
  have ec : eventProb ν (fun z => z.2.1 = z.1.1) ≤ S.knowledgeError := by
    apply eventProb_bind_le
    intro u
    change eventProb (μ.map (Prod.mk u)) _ ≤ _
    rw [eventProb_map]
    exact (S.repeat_challenge k u.1).le
  rw [et, twice, ep, eventProb_map]
  refine le_trans ?_ (add_le_add le_rfl ec)
  refine le_trans ?_ (eventProb_or_le _ _ _)
  apply eventProb_mono
  rintro ⟨⟨c, r⟩, ⟨d, s⟩⟩ ⟨hr, hs⟩
  by_cases h : d = c
  · exact Or.inr h
  left
  cases r <;> cases s <;> simp [P] at hr hs
  exact ss.sound x a c _ d _ (Ne.symm h) hr hs

/-- Run a simulator independently on each supplied hint. -/
def simulateList (sim : S.Simulator H) (x : S.Statement) : List H → PMF (List S.Transcript)
  | [] => PMF.pure []
  | h :: hs => (sim x h).bind fun t =>
    (simulateList sim x hs).bind fun ts => PMF.pure (t :: ts)

/-- Sampling the hints up front gives the same transcript batch. -/
theorem batch (μ : PMF H) (sim : S.Simulator H) (x : S.Statement) (q : Nat) :
    (copies μ q).bind (S.simulateList sim x) = copies (μ.bind (sim x)) q := by
  induction q with
  | zero => simp [copies, simulateList]
  | succ q ih =>
    simp only [copies, PMF.bind_bind, PMF.pure_bind, simulateList]
    congr 1
    funext y
    rw [PMF.bind_comm (copies ..), ← ih]
    simp only [PMF.bind_bind]

/-- A solver receives the public statement and only the sampled hints. -/
abbrev Solver (H W : Type) := S.Statement → List H → PMF (Option W)

/-- Success against the relation with a batch of hints. -/
def relationAdv (R : S.Statement → W → Prop) (hint : S.Statement → PMF H)
    (q : Nat) (B : S.Solver H W) : ℝ≥0∞ :=
  mean S.generate fun k =>
    eventProb ((copies (hint k.1) q).bind (B k.1)) (S.solves R k.1)

/-- The solver induced by a signature adversary. -/
def solver (ss : S.SpecialSoundness R) (sim : S.Simulator H)
    (A : S.Statement → S.Forger M) (h : Nat) : S.Solver H W :=
  fun x hs => (S.simulateList sim x hs).bind fun ts =>
    (S.passive A h (x, ts)).bind (S.pair ss x)

/-- Special soundness bounds the square of the hint-assisted success probability.
The two independent challenges contribute only the equal-challenge probability. -/
theorem hinted_sq (ss : S.SpecialSoundness R) (hint : S.Statement → PMF H)
    (sim : S.Simulator H) (A : S.Statement → S.Forger M) (h q : Nat) :
    winProb (S.hinted hint sim A h q) ^ 2 ≤
      S.relationAdv R hint q (S.solver ss sim A h) + S.knowledgeError := by
  let b := S.relationAdv R hint q (S.solver ss sim A h) + S.knowledgeError
  let μ := (S.simulated hint sim q).bind fun v =>
    (S.passive A h v).bind fun p => PMF.pure (v.1, p)
  let f := fun z : S.Statement × S.Plan => winProb (S.test z.1 z.2)
  let g := fun z : S.Statement × S.Plan => eventProb (S.pair ss z.1 z.2) (S.solves R z.1)
  have first : winProb (S.hinted hint sim A h q) = mean μ f := by
    simp only [hinted, observer, win_bind, μ, mean_bind, mean_pure, f]
  have second : mean μ g = S.relationAdv R hint q (S.solver ss sim A h) := by
    simp only [μ, simulated, mean_bind, mean_pure, relationAdv, g, ← S.batch]
    apply congrArg (mean S.generate)
    funext k
    simp only [solver, eventProb_bind_eq, mean, Kernel.wp, Kernel.state]
  have bound : mean μ (fun z => f z ^ 2) ≤ b := by
    unfold b
    rw [← second]
    exact mean_le_loss μ fun z _ => S.pair_bound ss z.1 z.2
  rw [first]
  exact (mean_sq μ f).trans bound

/-- A single concrete rule. Supply a bound on the distinguishing gap and a
squared error budget covering relation success and equal challenges. -/
theorem bound (ss : S.SpecialSoundness R) (hint : S.Statement → PMF H)
    (sim : S.Simulator H) (A : S.Statement → S.Forger M) (h q : Nat)
    {δ ε η : ℝ≥0∞} (bounded : ∀ x, S.Bounded (A x) h q) (spread : S.Spread δ)
    (zk : S.gap hint sim q (S.observer A h) ≤ ε)
    (hard : S.relationAdv R hint q (S.solver ss sim A h) + S.knowledgeError ≤ η ^ 2) :
    winProb (S.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * (ε + η) +
      q * (((h + q : Nat) : ℝ≥0∞) * δ) := by
  have small : winProb (S.hinted hint sim A h q) ≤ η := by
    apply le_of_not_gt
    intro hgt
    exact ((ENNReal.pow_lt_pow_left_iff (n := 2) (by decide)).mpr hgt).not_ge
      ((S.hinted_sq ss hint sim A h q).trans hard)
  exact (S.withHints hint sim A h q bounded spread).trans
    (add_le_add (mul_le_mul_right (add_le_add zk small) _) le_rfl)

end
end FiatShamir.Sigma
