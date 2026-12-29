module

public import Foundation.Isogeny.SeaSign.Transfer

/-!
# The class action relation and a concrete SeaSign bound

The target game is Problem 2 of De Feo and Galbraith. Its starting public
curve comes from the small secret box, not a uniform class group sampler.
-/

@[expose] public section

namespace SeaSign.Suite

open Foundation.Probability FiatShamir CSIDH
open scoped Classical ENNReal
noncomputable section

variable (P : Suite) {M : Type}

/-- Any ideal class mapping the base to the published key is a witness. -/
def relates (x : P.Curve) (g : P.G) : Prop := g • P.base = x

/-- Positions at which the verifier bits differ. -/
def differences (c d : P.Challenge) :=
  Finset.univ.filter fun j => c j ≠ d j

/-- Class relation certified by two openings of a single commitment vector. -/
def pair (c : P.Challenge) (σ : P.Signature) (d : P.Challenge) (τ : P.Signature) :
    Option P.G :=
  if h : (P.differences c d).Nonempty then
    let j := (P.differences c d).min' h
    let r := classOf P.prime (σ.1 j)
    let s := classOf P.prime (τ.1 j)
    some (if c j then r⁻¹ * s else s⁻¹ * r)
  else none

private theorem step (x : P.Curve) (r s : P.G) (b e : Bool) (ne : b ≠ e)
    (h : r • (if b then x else P.base) = s • (if e then x else P.base)) :
    P.relates x (if b then r⁻¹ * s else s⁻¹ * r) := by
  cases b <;> cases e <;> simp_all [relates, mul_smul]
  rw [← h, inv_smul_smul]

/-- Two valid responses with distinct challenges suffice, even when the
exponent map is far from injective. -/
theorem opening (x : P.Curve) (u : P.Commitment) (c : P.Challenge) (σ : P.Signature)
    (d : P.Challenge) (τ : P.Signature) (ne : c ≠ d)
    (hc : P.check x u c (some σ) = true) (hd : P.check x u d (some τ) = true) :
    ∃ g, P.pair c σ d τ = some g ∧ P.relates x g := by
  obtain ⟨rfl, h⟩ := of_decide_eq_true hc
  obtain ⟨rfl, h'⟩ := of_decide_eq_true hd
  have diff : (P.differences σ.2 τ.2).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j := (P.differences σ.2 τ.2).min' diff
  rw [pair, dif_pos diff]
  exact ⟨_, rfl, P.step x _ _ _ _ (Finset.mem_filter.mp (Finset.min'_mem _ diff)).2
    (congrFun (h.trans h'.symm) j)⟩

/-- Failed responses cannot satisfy the premises of special soundness. -/
def sound : P.protocol.SpecialSoundness P.relates where
  extract := fun _ _ c σ d τ => σ.bind fun r => τ.bind fun s => P.pair c r d s
  sound := by
    intro x u c σ d τ ne hc hd
    rcases σ with _ | r
    · contradiction
    rcases τ with _ | s
    · contradiction
    exact P.opening x u c r d s ne hc hd

/-- Input and output of Problem 2, with an explicit failure outcome. -/
abbrev Solver := P.Curve → PMF (Option P.G)

/-- Class action inversion game with a fresh small-box key. -/
def advantage (B : P.Solver) : ℝ≥0∞ :=
  mean (uniform P.Secret) fun a =>
    eventProb (B (P.publish a)) (fun o => ∃ g, o = some g ∧ P.relates (P.publish a) g)

/-- The public simulation and two-opening argument use no secret-side hint. -/
def reduction (A : P.Curve → P.Attack M) (h q : Nat) : P.Solver :=
  fun x => (FiatShamir.Sigma.copies (P.simulate x) q).bind fun ts =>
    (P.protocol.passive (fun y => P.expand y (A y)) h (x, ts)).bind
      (P.protocol.pair P.sound x)

/-- Remove the empty hints from the generic relation game. -/
theorem advantage_eq (A : P.Curve → P.Attack M) (h q : Nat) :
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
  have e (x : P.Curve) := P.protocol.batch (PMF.pure ()) (fun y _ => P.simulate y) x q
  simp only [PMF.pure_bind] at e
  erw [← PMF.bind_bind (FiatShamir.Sigma.copies (PMF.pure ()) q), e]
  rfl

theorem square (A : P.Curve → P.Attack M) (h q : Nat) :
    winProb (P.passive A h q) ^ 2 ≤
      P.advantage (P.reduction A h q) + ((2 ^ P.t : Nat) : ℝ≥0∞)⁻¹ := by
  rw [P.advantage_eq, ← P.challenge_error]
  exact P.protocol.hinted_sq P.sound (fun _ => PMF.pure ()) (fun x _ => P.simulate x)
    (fun y => P.expand y (A y)) h q

/-- Quantitative classical ROM security including the cost of failed attempts. -/
theorem bound (A : P.Curve → P.Attack M) (h q : Nat) {η δ : ℝ≥0∞}
    (budget : ∀ x, P.Bounded (A x) h q) (spread : P.Spread δ)
    (hard : P.advantage (P.reduction A h q) + ((2 ^ P.t : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb (P.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * η + q * (((h + q : Nat) : ℝ≥0∞) * δ) := by
  have small : winProb (P.passive A h q) ≤ η := by
    apply le_of_not_gt
    intro e
    exact ((ENNReal.pow_lt_pow_left_iff (n := 2) (by decide)).mpr e).not_ge
      ((P.square A h q).trans hard)
  exact (P.transfer A h q budget spread).trans (add_le_add (mul_le_mul_right small _) le_rfl)

end
end SeaSign.Suite
