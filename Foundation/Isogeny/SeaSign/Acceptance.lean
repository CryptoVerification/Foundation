module

public import Foundation.Isogeny.SeaSign.Game
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Acceptance of a fresh signing attempt

The exact rate is bounded below by exp(−1). It applies to a fresh random
oracle. Later adaptive attempts are handled by the programming estimate.
-/

@[expose] public section

namespace SeaSign

open Foundation.Probability FiatShamir CryptoOracle.RandomOracle
open scoped Classical ENNReal
noncomputable section

private theorem estimate (m B : ℕ) :
    Real.exp (-1) ≤
      ((2 * ((m : ℝ) * B) + 1) / (2 * (m * (B : ℝ) + B) + 1)) ^ m := by
  by_cases hz : m = 0
  · rw [hz, pow_zero]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hz
  have e : (2 * (m * (B : ℝ) + B) + 1) / (2 * (m * (B : ℝ)) + 1) ≤
      Real.exp ((m : ℝ)⁻¹) := by
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith
  have p := pow_le_pow_left₀ (by positivity) e m
  rw [← Real.exp_nat_mul, mul_inv_cancel₀ hm.ne'] at p
  rw [Real.exp_neg, ← inv_div, inv_pow]
  exact (inv_le_inv₀ (Real.exp_pos 1) (by positivity)).mpr p

theorem Shape.lower (D : Shape) : Real.exp (-1) ≤ (D.coin true).toReal := by
  rw [D.rate, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Shape.wide, Shape.radius]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
    estimate (D.n * D.t) D.B

theorem Shape.third (D : Shape) : (1 : ℝ) / 3 < (D.coin true).toReal := by
  apply lt_of_lt_of_le _ D.lower
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three

namespace Suite

variable (P : Suite) {M : Type}

/-- On the first request, the signer exposes the public flag and, on
success, the response and challenge from the simulated transcript. -/
theorem fresh_sign (a : P.Secret) (m : M) :
    ROM.run (P.sign a m) [] = P.coin.bind fun yes =>
      if yes then (P.simulate (P.publish a)).map (fun z => z.2.2)
      else PMF.pure none := by
  let read : Option P.protocol.Transcript → Option P.Signature := fun o => o.bind (·.2.2)
  have e := congrArg (PMF.map read) (P.simulation a)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at e
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [sign, ROM.run, fresh [] _ List.lookup_nil, PMF.bind_map, Function.comp_def]
    apply congrArg (PMF.bind (uniform P.Nonce))
    funext f
    change (uniform P.Challenge).bind _ = _
    exact congrArg (PMF.bind _) (funext fun c => by
      change PMF.pure (P.respond a f c) = PMF.pure (read (P.visible a c f))
      unfold read visible
      cases P.respond a f c <;> rfl)
  · apply congrArg (PMF.bind P.coin)
    funext yes
    cases yes <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def, read] <;> rfl

/-- Exact success probability at an empty table. -/
theorem fresh_rate (a : P.Secret) (m : M) :
    eventProb (ROM.run (P.sign a m) []) (·.isSome = true) = P.coin true := by
  rw [P.fresh_sign, eventProb_bind_eq, tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, eventProb_pure]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
  erw [eventProb_map]
  unfold simulate
  erw [eventProb_bind_eq]
  have aux (c : P.Challenge) :
      eventProb ((uniform P.Response).map fun z =>
        (P.recover (P.publish a) (z, c), c, some (z, c)))
        (fun z => z.2.2.isSome = true) = 1 := by
    rw [eventProb_map]
    simp [eventProb]
    exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  have h : (∑' c, uniform P.Challenge c *
      eventProb ((uniform P.Response).map fun z =>
        (P.recover (P.publish a) (z, c), c, some (z, c)))
        (fun z => z.2.2.isSome = true)) = 1 := by
    simp only [aux, mul_one, PMF.tsum_coe]
  exact (congrArg (fun r => P.coin true * r) h).trans (mul_one _)

end Suite
end
end SeaSign
