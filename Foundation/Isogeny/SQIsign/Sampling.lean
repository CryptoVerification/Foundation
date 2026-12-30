module

public import Foundation.Isogeny.SQIsign.Inert
public import Foundation.Probability.Discrete
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Sampling with the inert basis

Algorithm 4.71 uses an odd representative modulo 2N after the modular
square root and the sign draw. Algorithm 4.78 draws four centered
integers. The idealized uniform box is distinguished from the law
of concrete PRNG outputs.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny Foundation.Probability
open scoped ENNReal

variable {p n : Nat} [m : Modulus p]

/-- The residue of Y after reducing the CRT result modulo 2N, before sign. -/
def liftOdd (n r : Nat) := if r % 2 = 1 then r else r + n

/-- The sign and exact division in the last three lines of Algorithm 4.71. -/
def ordinate (n r : Nat) (sign : Bool) :=
  let z := liftOdd n r
  ((if sign then 2*n - z else z) - 1) / 2

omit m in
theorem odd_range (hn : Odd n) {r : Nat} (hr : r < n) :
    liftOdd n r < 2*n ∧ liftOdd n r % 2 = 1 ∧ liftOdd n r ≡ r [MOD n] := by
  rw [Nat.odd_iff] at hn
  unfold liftOdd
  split
  · exact ⟨by omega, by assumption, .refl _⟩
  · exact ⟨by omega, by omega, by simp [Nat.ModEq]⟩

omit m in
theorem crt (hn : Odd n) {r z : Nat} (hr : r < n) (hz : z % 2 = 1)
    (eq : z % n = r) : z % (2*n) = liftOdd n r := by
  have h := Nat.mod_lt z (show 0 < 2*n by omega)
  have a := Nat.mod_mod_of_dvd z (dvd_mul_left n 2)
  have b := Nat.mod_mod_of_dvd z (dvd_mul_right 2 n)
  have t := Nat.mod_add_div (z % (2*n)) n
  have bound : z % (2*n) / n < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h
  have cases : z % (2*n) / n = 0 ∨ z % (2*n) / n = 1 := (show ∀ a : Nat, a < 2 → a = 0 ∨ a = 1 by omega) _ bound
  rw [Nat.odd_iff] at hn
  unfold liftOdd
  rcases cases with e | e <;> rw [e] at t <;> split <;> omega

theorem proposal (hn : Odd n) {r : Nat} (hr : r < n) (x : Fin n)
    (root : n ∣ r^2 + 4*x.val^2 + p) (s : Bool) :
    ordinate n r s < n ∧ valid p n x.val (ordinate n r s) := by
  obtain ⟨bound, odd, mod⟩ := odd_range hn hr
  let z := if s then 2*n - liftOdd n r else liftOdd n r
  have hz : z < 2*n ∧ z % 2 = 1 := by unfold z; split <;> omega
  have hz2 : z ^ 2 ≡ r ^ 2 [MOD n] := by
    apply Nat.ModEq.trans _ (mod.pow 2)
    unfold z
    split
    · rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub bound.le]
      push_cast
      exact ⟨4*((liftOdd n r : ℤ) - n), by ring⟩
    · exact .refl _
  have div := Nat.modEq_zero_iff_dvd.mp (((hz2.add_right (4*x.val^2)).add_right p).trans
    (Nat.modEq_zero_iff_dvd.mpr root))
  let y := ordinate n r s
  have hy : y = (z-1)/2 := rfl
  have e : z = 2*y+1 := by omega
  have k : p + 1 = 4 * ((p+1)/4) := by have := m.residue; omega
  have eq : z^2 + 4*x.val^2 + p = 4 * (x.val^2 + y^2 + y + (p+1)/4) := by
    rw [e]
    linear_combination k
  rw [eq] at div
  have co : n.Coprime 4 := (Nat.coprime_two_right.mpr hn).pow_right 2
  refine ⟨show y < n by omega, ?_⟩
  unfold valid
  exact_mod_cast Int.ofNat_dvd.mpr (co.dvd_of_dvd_mul_left div)

/-- Four choices in the inclusive integer interval [-b,b]. -/
abbrev Box (b : Nat) := Fin 4 → Fin (2*b+1)

variable {b : Nat}

def center (u : Box b) : Coeff :=
  ((u 0).val - (b : ℤ), (u 1).val - (b : ℤ), (u 2).val - (b : ℤ), (u 3).val - (b : ℤ))

theorem centered (u : Box b) (i : Fin 4) :
    -(b : ℤ) ≤ (u i).val - (b : ℤ) ∧ (u i).val - (b : ℤ) ≤ b := by
  have := (u i).isLt
  omega

theorem center_injective : Function.Injective (center (b := b)) := by
  intro u v eq
  simp only [center, Prod.mk.injEq, sub_left_inj, Nat.cast_inj] at eq
  funext i
  apply Fin.ext
  fin_cases i <;> tauto

/-- Algorithm 4.78 in integral coordinates for the basis of Algorithm 4.66. -/
def draw (p : Nat) [Modulus p] (n : Nat) (x y : ℤ) (u : Box b) :=
  entry p (lattice n x y (center u))

theorem draw_support (x y : ℤ) (μ : PMF (Box b)) (z : order p)
    (h : z ∈ (μ.map (draw p n x y)).support) : z ∈ inert p n x y := by
  obtain ⟨u,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact sample_mem _ _ _ _ _

theorem draw_mass (p : Nat) [Modulus p] (pos : 0 < n) (x y : ℤ) (u : Box b) (μ : PMF (Box b)) :
    (μ.map (draw p n x y)) (draw p n x y u) = μ u := by
  classical
  have inj : Function.Injective (draw (b := b) p n x y) :=
    (entry_injective p).comp ((lattice_injective pos x y).comp center_injective)
  rw [PMF.map_apply, tsum_eq_single u]
  · simp
  · intro v hv
    exact if_neg (fun h => hv (inj h).symm)

theorem uniform_mass (p : Nat) [Modulus p] (pos : 0 < n) (x y : ℤ) (u : Box b) :
    ((uniform (Box b)).map (draw p n x y)) (draw p n x y u) =
      (((2*b+1)^4 : Nat) : ℝ≥0∞)⁻¹ := by
  rw [draw_mass p pos]
  simp [uniform, Box]


omit m in
/-- The prime-norm sampler has at least one acceptable abscissa for
every odd prime N. This does not require p to be a square modulo N. -/
theorem root_exists (p : Nat) (prime : Nat.Prime n) (odd : Odd n) :
    ∃ (x : Fin n) (r : Fin n), n ∣ r.val^2 + 4*x.val^2 + p := by
  have : Fact n.Prime := ⟨prime⟩
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq n (-(p : ZMod n))
  have two : (2 : ZMod n) ≠ 0 := Ring.two_ne_zero (by
    rw [ringChar.eq _ n]
    rintro rfl
    exact (show ¬ Odd (2 : Nat) by decide) odd)
  refine ⟨⟨(b / 2).val, (b / 2).val_lt⟩, ⟨a.val, a.val_lt⟩, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    show (4 : ZMod n) * (b / 2)^2 = b^2 by
      rw [show (4 : ZMod n) = 2^2 by norm_num, ← mul_pow, mul_div_cancel₀ _ two]]
  exact eq_neg_iff_add_eq_zero.mp h

end SQIsign.Quat
