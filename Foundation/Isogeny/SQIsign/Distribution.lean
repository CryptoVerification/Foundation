module

public import Foundation.Isogeny.SQIsign.Parameters
public import Foundation.Isogeny.SQIsign.Wire.HashSecurity

/-!
# Explicit commitment parameters in the classical SQIsign wire bound

Specialize the estimates in Proposition 2.4 of ePrint 2025/379 at one
prime-degree step. The graph estimate and the sampler's realization of
that walk remain hypotheses. The deduction handles arbitrary randomized
representative choices shared by the two distributions.
-/

@[expose] public section

namespace SQIsign

open FiatShamir Foundation.Probability Filter
open scoped ENNReal
noncomputable section

/-- Maximum mass after passing from invariants to curve representatives. -/
def Parameters.atom (s : Parameters) : ℝ≥0∞ := 12 / ((s.p - 1 : Nat) : ℝ≥0∞)

/-- One-step mixing error at degree at least p times the square of the challenge size. -/
def Parameters.distance (s : Parameters) : ℝ≥0∞ := 1 / ((2 ^ (s.bits + 1) : Nat) : ℝ≥0∞)

/-- Hypotheses on the underlying graph and on the representative-selection kernel.
The estimate is squared to avoid real square roots and divisions. -/
structure WalkLaw {S : Suite} (G : Geometry S) (μ : PMF S.Curve) where
  /-- Type of geometric j-invariants. -/
  J : Type
  /-- Forget the choice of Montgomery representative. -/
  j : S.Curve → J
  /-- Multiplicities in the mass formula. -/
  aut : J → Nat
  /-- Identity and negation are distinct. -/
  two : ∀ a, 2 ≤ aut (j a)
  /-- Stationary mass formula, written for the entire fiber over a given invariant. -/
  mass : ∀ a, eventProb G.stationary (fun b => j b = j a) *
    ((S.params.p - 1 : Nat) : ℝ≥0∞) * aut (j a) = 24
  /-- The starting and stationary laws on invariants after the public walk. -/
  walk : PMF J
  /-- Stationary distribution of invariants. -/
  stationary : PMF J
  /-- Common selection of the representative within each fiber. -/
  choose : J → PMF S.Curve
  /-- Actual commitment marginal. -/
  real : μ = walk.bind choose
  /-- Stationary commitment marginal. -/
  ideal : G.stationary = stationary.bind choose
  /-- Degree in the distribution theorem. -/
  degree : Nat
  /-- Table parameter bound. -/
  large : S.params.p * 2 ^ (2 * S.params.bits) ≤ degree
  /-- Nontrivial characteristic. -/
  prime : S.params.p.Prime
  /-- Distance on the invariant space. -/
  error : ℝ≥0∞
  /-- Statistical distance to stationarity on invariants. -/
  near : Close walk stationary error
  /-- The external one-step graph estimate. -/
  square : (4 : ℝ≥0∞) * degree * error ^ 2 ≤ S.params.p

namespace WalkLaw

variable {S : Suite} {G : Geometry S} {μ : PMF S.Curve} (W : WalkLaw G μ)

include W

theorem point (a : S.Curve) : eventProb G.stationary (· = a) ≤ S.params.atom := by
  have n : S.params.p - 1 ≠ 0 := by have := W.prime.one_lt; omega
  apply (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr n)) (by simp)).mpr
  have e : eventProb G.stationary (· = a) ≤
      eventProb G.stationary (fun b => W.j b = W.j a) :=
    eventProb_mono _ (fun _ h => congrArg W.j h)
  have r : (2 : ℝ≥0∞) ≤ W.aut (W.j a) := by exact_mod_cast W.two a
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp
  rw [mul_comm 2, mul_comm 2, show (12 : ℝ≥0∞) * 2 = 24 by norm_num, ← W.mass a]
  gcongr

theorem error_le : W.error ≤ S.params.distance := by
  have s : (2 ^ (S.params.bits + 1) : Nat) ≠ 0 := by positivity
  apply (ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr s)) (by simp)).mpr
  suffices h : (W.error * ((2 ^ (S.params.bits + 1) : Nat) : ℝ≥0∞)) ^ 2 ≤ 1 by
    by_contra! n
    exact (not_lt_of_ge h) (one_lt_pow₀ n (by decide))
  apply (ENNReal.mul_le_mul_iff_right
    (Nat.cast_ne_zero.mpr W.prime.ne_zero) (by simp)).mp
  rw [mul_one, mul_pow, ← Nat.cast_pow, ← mul_assoc, mul_comm _ (W.error ^ 2),
    mul_assoc, ← Nat.cast_mul, mul_comm]
  refine le_trans ?_ W.square
  apply mul_le_mul_left
  norm_cast
  rw [← pow_mul, Nat.mul_comm (S.params.bits + 1), Nat.mul_add, Nat.mul_one, pow_add]
  simpa only [mul_assoc, mul_comm, mul_left_comm, show (2 : Nat) ^ 2 = 4 by decide] using
    (Nat.mul_le_mul_left 4 W.large)

theorem close : Close μ G.stationary S.params.distance := by
  intro D _
  rw [W.real, W.ideal]
  unfold observerGap
  rw [PMF.bind_bind, PMF.bind_bind]
  exact (W.near (fun j => (W.choose j).bind D) trivial).trans W.error_le

end WalkLaw

/-- A full public precision at least two bits larger than the challenge
length makes the atom bound at most twelve times the challenge error. -/
theorem Parameters.Valid.light {s : Parameters} {f c : Nat} (v : s.Valid f c) :
    s.atom ≤ 12 * ((2 ^ s.bits : Nat) : ℝ≥0∞)⁻¹ := by
  have e : 2 ^ (s.bits + 2) ≤ s.p + 1 := by
    rw [v.factor]
    exact (Nat.pow_le_pow_right (by decide) v.challenge).trans
      (Nat.le_mul_of_pos_left _ v.odd.pos)
  rw [pow_add] at e
  have pos : 0 < 2 ^ s.bits := by positivity
  have small : 2 ^ s.bits ≤ s.p - 1 := by omega
  exact ENNReal.div_le_div le_rfl (Nat.cast_le.mpr small)

namespace Wire

open CryptoOracle.RandomOracle

section Finite

variable {S : Suite} (I : Interface S)

/-- Classical byte-level EUF-CMA with explicit atom and distance bounds. -/
theorem walk_bound (G : Geometry S) (two : G.TwoOpenings)
    (body : S.Key → G.Hint → PMF S.Body) (μ : PMF S.Curve) (A : Bytes → HashAttack)
    (h q : Nat) {β η : ℝ≥0∞}
    (law : ∀ k ∈ S.keygen.support, (S.commit k.1 k.2).map Prod.fst = μ)
    (walk : WalkLaw G μ)
    (budget : ∀ x, (A (I.key x)).Bounded h q)
    (privacy : S.protocol.gap (G.hints μ) (G.simulator body) q
      (S.protocol.observer (fun x => S.expand x (I.translated A x)) h) ≤ β)
    (oneEnd : S.protocol.relationAdv G.OneEnd G.hsim q
        (S.protocol.solver (G.sound two) (G.simulator body)
          (fun x => S.expand x (I.translated A x)) h) +
      ((2 ^ S.params.bits : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb (I.hashGame A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * (β + q * S.params.distance + η) +
      q * (((h + q : Nat) : ℝ≥0∞) * (S.params.atom + S.params.distance)) :=
  I.hash_bound G two body μ A h q law walk.point walk.close budget privacy oneEnd

end Finite

variable {S : Nat → Suite} (I : ∀ n, Interface (S n))

/-- Asymptotic byte-level security under the one-step graph estimate and
the original computational assumptions. No further rate assumptions on
commitment spread or statistical distance are needed. -/
theorem walk_secure (A : HashFamily I)
    (G : ∀ n, Geometry (S n)) (two : ∀ n, (G n).TwoOpenings)
    (body : ∀ n, (S n).Key → (G n).Hint → PMF (S n).Body)
    (μ : ∀ n, PMF (S n).Curve)
    {f c : Nat → Nat} (param : ∀ n, (S n).params.Valid (f n) (c n))
    (bits : ∀ᶠ n in atTop, n ≤ (S n).params.bits)
    (law : ∀ n k, k ∈ (S n).keygen.support → ((S n).commit k.1 k.2).map Prod.fst = μ n)
    (walk : ∀ n, WalkLaw (G n) (μ n))
    {tests : (Nat → Nat) → Observer (protocols S) → Prop}
    {solvers : (Nat → Nat) →
      Solvers (protocols S) (fun n => (G n).Hint) (fun n => (G n).Map) → Prop}
    (privacy : HintWHVZK (protocols S) (fun n => (G n).hints (μ n))
      (fun n => (G n).simulator (body n)) tests)
    (hard : HardWithHints (protocols S) (fun n => (G n).OneEnd) (fun n => (G n).hsim)
      solvers)
    (observer : tests A.signs (fun n =>
      (S n).protocol.observer (A.expanded I n) (A.hashes n)))
    (solver : solvers A.signs (fun n => (S n).protocol.solver ((G n).sound (two n))
      ((G n).simulator (body n)) (A.expanded I n) (A.hashes n))) :
    Negligible (fun n => winProb ((I n).hashGame (A.attack n))) := by
  have negligible := challenge_negligible S bits
  refine hash_secure I A G two body μ bits law (fun n => (walk n).point)
    (fun n => (walk n).close) ?_ ?_ privacy hard observer solver
  · apply Negligible.mono _ (negligible.mul_polynomial (.const 12))
    intro n
    rw [Suite.knowledgeError]
    simpa only [Nat.cast_ofNat] using (param n).light
  · apply Negligible.mono _ negligible
    intro n
    rw [Parameters.distance, one_div, Suite.knowledgeError, ENNReal.inv_le_inv, Nat.cast_le]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

end Wire
end
end SQIsign
