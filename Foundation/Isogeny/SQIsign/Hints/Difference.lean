module

public import Foundation.Isogeny.SQIsign.Hints.Root
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Projective differences and precision conversion

The curve coefficient is normalized, as required by Algorithm 4.94.
The conjugations in lines 4 of Algorithm 4.92 and 25 of Algorithm 4.94
make both decisions independent of the projective representatives.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus

variable {p : Nat} [Modulus p]

/-- A finite projective representative (X : Z) of an affine coordinate x. -/
def Represents (P : K p × K p) (x : K p) : Prop := P.2 ≠ 0 ∧ P.1 = x * P.2

/-- The three coefficients in Equation (8) at C = 1. -/
structure Quad (p : Nat) where
  /-- Constant term. -/
  xx : K p
  /-- Negative half of the linear coefficient. -/
  xz : K p
  /-- Leading coefficient. -/
  zz : K p

/-- Algorithm 4.91 on the normalized curve. -/
def biquadratic (A : K p) (P Q : K p × K p) : Quad p :=
  ⟨(P.1 * Q.1 - P.2 * Q.2) ^ 2,
    (P.1 * Q.1 + P.2 * Q.2) * (P.1 * Q.2 + P.2 * Q.1) + 2 * A * P.1 * Q.1 * P.2 * Q.2,
    (P.1 * Q.2 - P.2 * Q.1) ^ 2⟩

/-- Algorithm 4.92, using the specified Fp2SQRT on the scaled discriminant. -/
def difference (A : K p) (P Q : K p × K p) : K p × K p :=
  let B := biquadratic A P Q
  let g := star (P.1 * Q.2 - P.2 * Q.1) ^ 2
  let d := root ((g * B.xz) ^ 2 - (g * B.xx) * (g * B.zz))
  (g * B.xz - d, g * B.zz)

/-- The sign test in lines 25–26 of Algorithm 4.94. -/
def switch (P Q : K p × K p) : Bool :=
  let z := (P.1 * Q.2 - P.2 * Q.1) * star P.2 * star Q.2 *
    (P.2 * star P.2) * (Q.2 * star Q.2)
  decide (root (z ^ 2) = z)

/-- Affine choice between the two roots. -/
def pick (a b : K p) : K p :=
  if root ((a - b) ^ 2) = a - b then b else a

theorem pick_mem (a b : K p) : pick a b = a ∨ pick a b = b := by
  unfold pick
  split <;> simp

theorem pick_swap (a b : K p) : pick a b = pick b a := by
  have h : root ((a - b) ^ 2) = a - b ∨ root ((a - b) ^ 2) = b - a := by
    rw [← neg_sub a b]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (root_sq (a - b))
  rw [pick, pick, show (b - a) ^ 2 = (a - b) ^ 2 by ring]
  split <;> split
  · rename_i h1 h2
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (odd p)
    linear_combination h1 - h2
  · rfl
  · rfl
  · exact False.elim (h.elim (by assumption) (by assumption))

private theorem normProduct (z : K p) : base (norm z) = z * star z := by
  rw [base, norm_eq, QuadraticAlgebra.algebraMap_norm_eq_mul_star]

theorem switch_eq {P Q : K p × K p} {a b : K p}
    (h : Represents P a) (k : Represents Q b) :
    switch P Q = decide (root ((a - b) ^ 2) = a - b) := by
  have ne := norm_ne (mul_ne_zero h.1 k.1)
  have e : (P.1 * Q.2 - P.2 * Q.1) * star P.2 * star Q.2 *
      (P.2 * star P.2) * (Q.2 * star Q.2) = base (norm (P.2 * Q.2) ^ 2) * (a - b) := by
    rw [h.2, k.2, base, map_pow, ← base, normProduct, star_mul]
    ring
  rw [switch, e, scaled_sign ne, decide_eq_decide,
    mul_right_inj' (base_ne (pow_ne_zero _ ne))]

/-- The two affine output coordinates are the roots of Equation (8). -/
structure PairRoots (A x y a b : K p) : Prop where
  /-- Sum of the two coordinates after clearing denominators. -/
  sum : (a + b) * (x - y) ^ 2 = 2 * ((x * y + 1) * (x + y) + 2 * A * x * y)
  /-- Product after clearing denominators. -/
  prod : a * b * (x - y) ^ 2 = (x * y - 1) ^ 2

private theorem sign_half (hp : p % 8 = 7) (z : K p) :
    root ((z / 2) ^ 2) = root (z ^ 2) / 2 := by
  obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq _).mp (two_square hp)
  have ne : c ≠ 0 := by intro e; apply two (p := p); rw [hc, e, zero_pow (by decide : 2 ≠ 0)]
  have h : base (c ^ 2) = 2 := by rw [← hc, base, map_ofNat]
  have e := scaled_sign ne (z / 2)
  rw [h, mul_div_cancel₀ _ (odd p)] at e
  rw [eq_div_iff (odd p), mul_comm, ← e]

private theorem pick_eq (hp : p % 8 = 7) (a b : K p) :
    (a + b) / 2 - root (((a - b) / 2) ^ 2) = pick a b := by
  rw [sign_half hp, pick]
  split
  · rename_i e
    rw [e]
    have := odd p
    field_simp
    ring
  · rename_i e
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (root_sq (a - b))).resolve_left e]
    have := odd p
    field_simp
    ring

variable {P Q : K p × K p} {A x y a b : K p}

private theorem coefficients (h : Represents P x) (k : Represents Q y) (r : PairRoots A x y a b) :
    let B := biquadratic A P Q
    B.xz = B.zz * ((a + b) / 2) ∧ B.xx = B.zz * (a * b) := by
  have := odd p
  simp only [biquadratic, h.2, k.2]
  constructor
  · field_simp
    linear_combination -P.2 ^ 2 * Q.2 ^ 2 * r.sum
  · linear_combination -P.2 ^ 2 * Q.2 ^ 2 * r.prod

/-- Algorithm 4.92 makes exactly the affine sign choice, for every scaling. -/
theorem difference_correct (hp : p % 8 = 7) (h : Represents P x) (k : Represents Q y)
    (ne : x ≠ y) (r : PairRoots A x y a b) :
    Represents (difference A P Q) (pick a b) := by
  let d := P.1 * Q.2 - P.2 * Q.1
  have hd : d ≠ 0 := by
    rw [show d = (x - y) * P.2 * Q.2 by unfold d; rw [h.2, k.2]; ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne) h.1) k.1
  let g := star d ^ 2
  let B := biquadratic A P Q
  let c := norm d
  have hc : c ≠ 0 := norm_ne hd
  have zz : g * B.zz = base (c ^ 2) := by
    change star d ^ 2 * d ^ 2 = base (norm d ^ 2)
    rw [base, map_pow, ← base, normProduct, mul_pow, mul_comm]
  obtain ⟨xz, xx⟩ := coefficients h k r
  have xz' : g * B.xz = base (c ^ 2) * ((a + b) / 2) := by
    rw [← zz, mul_assoc]
    exact congrArg (g * ·) xz
  have xx' : g * B.xx = base (c ^ 2) * (a * b) := by
    rw [← zz, mul_assoc]
    exact congrArg (g * ·) xx
  have disc : (g * B.xz) ^ 2 - g * B.xx * (g * B.zz) =
      (base (c ^ 2) * ((a - b) / 2)) ^ 2 := by
    rw [xz', xx', zz]
    have := odd p
    field_simp
    ring
  change g * B.zz ≠ 0 ∧ g * B.xz - root ((g * B.xz) ^ 2 - g * B.xx * (g * B.zz)) =
    pick a b * (g * B.zz)
  rw [disc, scaled_sign hc, xz', zz, ← mul_sub, pick_eq hp, mul_comm]
  exact ⟨base_ne (pow_ne_zero _ hc), rfl⟩

/-- The precision adjustment agrees with a fresh projective difference. -/
theorem adjust (hp : p % 8 = 7) (h : Represents P x) (k : Represents Q y)
    (ne : x ≠ y) (r : PairRoots A x y a b)
    {T U : K p × K p} (ht : Represents T a) (hu : Represents U b) :
    Represents (difference A P Q) (if switch T U then b else a) := by
  simp only [switch_eq ht hu, decide_eq_true_eq]
  exact difference_correct hp h k ne r

end SQIsign.Hints
