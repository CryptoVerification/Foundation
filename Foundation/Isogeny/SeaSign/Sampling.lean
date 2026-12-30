module

public import Foundation.FiatShamir
public import Foundation.Isogeny.CSIDH.Action

/-!
# SeaSign's translated boxes

All entries are centered finite integers. For every fixed challenge vector
the accepted inputs are in bijection with the smaller response box. This
includes the all-zero challenge and does not assume uniform ideal classes.
-/

@[expose] public section

namespace SeaSign

open Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

/-- Secret dimension, number of parallel rounds and secret radius. -/
structure Shape where
  /-- Number of split-prime coordinates in a vector. -/
  n : Nat
  /-- Number of parallel rounds. -/
  t : Nat
  /-- Each long-term exponent lies in [−B,B]. -/
  B : Nat

namespace Shape

variable (D : Shape)

/-- The response radius ntB. -/
def radius := D.n * D.t * D.B
/-- The nonce radius (nt+1)B. -/
def wide := D.radius + D.B
/-- One independent secret vector. -/
abbrev Secret := CSIDH.Secret D.n D.B
/-- A bit for each round. -/
abbrev Challenge := Fin D.t → Bool
/-- Nonces before rejection. -/
abbrev Nonce := Fin D.t → CSIDH.Secret D.n D.wide
/-- Responses within the accepted box. -/
abbrev Response := Fin D.t → CSIDH.Secret D.n D.radius

/-- Offset after translating both intervals to start at zero. -/
def offset (a : D.Secret) (c : D.Challenge) (j : Fin D.t) (i : Fin D.n) : Nat :=
  if c j then (a i).val else D.B

theorem offset_le (a : D.Secret) (c : D.Challenge) (j : Fin D.t) (i : Fin D.n) :
    D.offset a c j i ≤ 2 * D.B := by
  unfold offset
  have := (a i).isLt
  split <;> omega

/-- Canonical preimage of every admissible response. -/
def pad (a : D.Secret) (c : D.Challenge) (z : D.Response) : D.Nonce :=
  fun j i => ⟨(z j i).val + D.offset a c j i, by
    have := D.offset_le a c j i
    have := (z j i).isLt
    unfold wide
    omega⟩

/-- All entries must be admissible simultaneously. -/
def Fits (a : D.Secret) (c : D.Challenge) (f : D.Nonce) : Prop :=
  ∀ j i, D.offset a c j i ≤ (f j i).val ∧
    (f j i).val < D.offset a c j i + (2 * D.radius + 1)

/-- Subtract the selected secret, rejecting out-of-range responses for
both bit values. -/
def sample (a : D.Secret) (c : D.Challenge) (f : D.Nonce) : Option D.Response :=
  if h : D.Fits a c f then
    some fun j i => ⟨(f j i).val - D.offset a c j i, by have := h j i; omega⟩
  else none

theorem sample_pad (a : D.Secret) (c : D.Challenge) (z : D.Response) :
    D.sample a c (D.pad a c z) = some z := by
  have h : D.Fits a c (D.pad a c z) := by
    intro j i
    have := (z j i).isLt
    simp only [pad]
    omega
  rw [sample, dif_pos h]
  exact congrArg some (by funext j i; apply Fin.ext; simp [pad])

theorem accepted (a : D.Secret) (c : D.Challenge) (z : D.Response) (f : D.Nonce) :
    D.sample a c f = some z ↔ f = D.pad a c z := by
  constructor
  · unfold sample
    split
    · next h =>
      rintro eq
      cases Option.some.inj eq
      funext j i
      apply Fin.ext
      exact (Nat.sub_add_cancel (h j i).1).symm
    · simp
  · rintro rfl
    exact D.sample_pad a c z

/-- The encoded equation is exactly the signed-integer response equation. -/
theorem centered (a : D.Secret) (c : D.Challenge) (z : D.Response)
    (j : Fin D.t) (i : Fin D.n) :
    CSIDH.exponent (D.pad a c z j) i =
      CSIDH.exponent (z j) i + if c j then CSIDH.exponent a i else 0 := by
  simp only [CSIDH.exponent, pad, offset, wide]
  split <;> omega

/-- Actual rejection-sampling distribution at fixed verifier coins. -/
def law (a : D.Secret) (c : D.Challenge) :=
  (uniform D.Nonce).map (D.sample a c)

theorem mass (a : D.Secret) (c : D.Challenge) (z : D.Response) :
    D.law a c (some z) = (Fintype.card D.Nonce : ℝ≥0∞)⁻¹ := by
  rw [law, PMF.map_apply, tsum_eq_single (D.pad a c z)]
  · simp [sample_pad, uniform, PMF.uniformOfFintype_apply]
  · intro f hf
    exact if_neg fun e => hf ((D.accepted a c z f).mp e.symm)

/-- Public coin with exactly the acceptance probability of a fresh trial. -/
def coin : PMF Bool :=
  (D.law (fun _ => 0) (fun _ => false)).map Option.isSome

theorem coin_true : D.coin true =
    (Fintype.card D.Response : ℝ≥0∞) * (Fintype.card D.Nonce : ℝ≥0∞)⁻¹ := by
  rw [coin, PMF.map_apply, tsum_fintype, Fintype.sum_option]
  simp [mass]

private theorem option_ext {X : Type} [Fintype X] {μ ν : PMF (Option X)}
    (h : ∀ x, μ (some x) = ν (some x)) : μ = ν := by
  have total := μ.tsum_coe.trans ν.tsum_coe.symm
  simp only [tsum_fintype, Fintype.sum_option, h] at total
  ext x
  cases x with
  | some x => exact h x
  | none =>
    exact (ENNReal.add_left_inj (ENNReal.sum_ne_top.mpr fun _ _ => ν.apply_ne_top _)).mp total

/-- Exact public simulation of the failure flag and response at every fixed
challenge. The public coin has no dependence on either secret or challenge. -/
theorem rejection (a : D.Secret) (c : D.Challenge) :
    D.law a c = D.coin.bind fun yes =>
      if yes then (uniform D.Response).map some else PMF.pure none := by
  apply option_ext
  intro z
  rw [mass, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_apply, reduceCtorEq, mul_zero, add_zero,
    PMF.map_apply, Option.some.injEq, tsum_ite_eq', coin_true]
  simp only [uniform, PMF.uniformOfFintype_apply]
  rw [mul_right_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (ENNReal.natCast_ne_top _), one_mul]

/-- The exact one-shot acceptance probability for a fresh hash address. -/
theorem rate : D.coin true =
    (((2 * D.radius + 1 : Nat) : ℝ≥0∞) / ((2 * D.wide + 1 : Nat) : ℝ≥0∞)) ^ (D.n * D.t) := by
  rw [coin_true]
  simp only [Response, Nonce, CSIDH.Secret, Fintype.card_pi_const, Fintype.card_fin,
    Nat.cast_pow, ← pow_mul, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

end Shape
end
end SeaSign
