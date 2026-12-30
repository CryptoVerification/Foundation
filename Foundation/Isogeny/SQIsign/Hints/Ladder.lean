module

public import Foundation.Isogeny.SQIsign.Hints.Curve
import Mathlib.Tactic.LinearCombination

/-!
# SQIsign Algorithms 4.84–4.87

The ladder invariant includes a nonzero projective representative at
infinity. Differential addition only requires that the fixed difference
has a nonzero finite abscissa.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus WeierstrassCurve.Affine

variable {p : Nat} [Modulus p] {A : K p}

/-- An x-only projective coordinate. -/
abbrev XZ (p : Nat) := K p × K p

/-- Projective invariant, rejecting (0 : 0) even at infinity. -/
def Rep (P : Points A) (U : XZ p) : Prop :=
  if P = 0 then U.1 ≠ 0 ∧ U.2 = 0 else Represents U (X P)

/-- Projective constants (A24 : C24). -/
def Constants (A : K p) (M : XZ p) : Prop :=
  M.2 ≠ 0 ∧ 4 * M.1 = (A + 2) * M.2

theorem unscaled (A : K p) : Constants A (A + 2, 4) :=
  ⟨by change (4 : K p) ≠ 0; rw [show (4 : K p) = 2 ^ 2 by ring]; exact pow_ne_zero _ (odd p),
    mul_comm _ _⟩

theorem scaled (A : K p) : Constants A ((A + 2) / 4, 1) := by
  refine ⟨one_ne_zero, ?_⟩
  change 4 * ((A + 2) / 4) = (A + 2) * 1
  rw [mul_one, mul_div_cancel₀ _ (unscaled A).1]

/-- Projective doubling, Algorithm 4.84. -/
def xDBL (M P : XZ p) : XZ p :=
  let x := (P.1 + P.2) ^ 2
  let z := (P.1 - P.2) ^ 2
  let w := x - z
  (x * (z * M.2), (w * M.1 + z * M.2) * w)

/-- Differential addition, Algorithm 4.85. -/
def xADD (P Q D : XZ p) : XZ p :=
  let u := (P.1 + P.2) * (Q.1 - Q.2)
  let v := (P.1 - P.2) * (Q.1 + Q.2)
  (D.2 * (u + v) ^ 2, D.1 * (u - v) ^ 2)

variable {M U V D : XZ p} {P Q : Points A} {x y : K p}

theorem Rep.finite (h : Rep P U) (fin : P ≠ 0) : Represents U (X P) := by
  rwa [Rep, if_neg fin] at h

private theorem double_formula (cm : Constants A M) (h : Represents U x) :
    xDBL M U =
      ((x ^ 2 - 1) ^ 2 * (M.2 * U.2 ^ 4), 4 * rhs A x * (M.2 * U.2 ^ 4)) := by
  simp only [xDBL, h.2, rhs]
  congr 1
  · ring
  · linear_combination 4 * x ^ 2 * U.2 ^ 4 * cm.2

private theorem double_nz (reg : A ^ 2 ≠ 4) (root : rhs A x = 0) : x ^ 2 - 1 ≠ 0 := by
  intro e
  have h := sub_eq_zero.mp e
  rcases mul_eq_zero.mp root with hx | hx
  · rw [hx, zero_pow (by decide : 2 ≠ 0)] at h
    exact zero_ne_one h
  apply reg
  have a : A * x = -2 := by linear_combination hx - h
  have q := congrArg (fun z => z ^ 2) a
  change (A * x) ^ 2 = (-2 : K p) ^ 2 at q
  rw [mul_pow, h, mul_one] at q
  rw [q]
  ring

theorem Rep.double (reg : A ^ 2 ≠ 4) (cm : Constants A M) (h : Rep P U) :
    Rep ((2 : Nat) • P) (xDBL M U) := by
  cases P with
  | zero =>
    change Rep (0 : Points A) U at h
    rw [Rep, if_pos rfl] at h
    change Rep ((2 : Nat) • (0 : Points A)) (xDBL M U)
    rw [nsmul_zero, Rep, if_pos rfl]
    simp [xDBL, h.2, h.1, cm.1]
  | some x y hp =>
    have f := h.finite (Point.some_ne_zero _)
    change Represents U x at f
    have nz := mul_ne_zero cm.1 (pow_ne_zero 4 f.1)
    rw [double_formula cm f, Rep]
    split
    · rename_i e
      have hz : rhs A x = 0 := by rw [← equation.mp hp.1, (two_y hp).mp e]; simp
      exact ⟨mul_ne_zero (pow_ne_zero _ (double_nz reg hz)) nz, by simp [hz]⟩
    · rename_i e
      have hy := mt (two_y hp).mpr e
      have nr : rhs A x ≠ 0 := (equation.mp hp.1) ▸ pow_ne_zero 2 hy
      have den := mul_ne_zero (show (4 : K p) ≠ 0 from (unscaled A).1) nr
      refine ⟨mul_ne_zero den nz, ?_⟩
      simp only [double_eq hp hy, ← mul_assoc, div_mul_cancel₀ _ den]

theorem xADD_swap (U V D : XZ p) : xADD U V D = xADD V U D := by
  simp only [xADD]
  congr 1 <;> ring

private theorem add_formula (h : Represents U x) (k : Represents V y) :
    xADD U V D =
      (D.2 * ((2 * U.2 * V.2) * (x * y - 1)) ^ 2,
       D.1 * ((2 * U.2 * V.2) * (x - y)) ^ 2) := by
  simp only [xADD, h.2, k.2]
  congr 1 <;> ring

/-- Correctness of differential addition at distinct affine coordinates. -/
theorem xADD_correct {a b : K p} (h : Represents U x) (k : Represents V y)
    (ne : x ≠ y) (r : PairRoots A x y a b) (d : Represents D a) (nz : a ≠ 0) :
    Represents (xADD U V D) b := by
  rw [add_formula h k]
  have f := mul_ne_zero (mul_ne_zero (odd p) h.1) k.1
  refine ⟨mul_ne_zero (d.2.symm ▸ mul_ne_zero nz d.1)
    (pow_ne_zero _ (mul_ne_zero f (sub_ne_zero.mpr ne))), ?_⟩
  dsimp only
  rw [d.2, mul_pow, ← r.prod]
  ring

private theorem add_zero_left (h : Rep (0 : Points A) U) (k : Rep Q V)
    (d : Represents D (X Q)) (nz : X Q ≠ 0) : Rep Q (xADD U V D) := by
  have fin : Q ≠ 0 := fun e => nz (by rw [e]; rfl)
  rw [Rep, if_pos rfl] at h
  rw [Rep, if_neg fin] at k ⊢
  have g : xADD U V D =
      (D.2 * (2 * U.1 * (X Q * V.2)) ^ 2, D.1 * (2 * U.1 * V.2) ^ 2) := by
    simp only [xADD, h.2, k.2]
    congr 1 <;> ring
  rw [g]
  have nd : D.1 ≠ 0 := d.2.symm ▸ mul_ne_zero nz d.1
  refine ⟨mul_ne_zero nd (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (odd p) h.1) k.1)), ?_⟩
  dsimp only
  rw [d.2]
  ring

private theorem add_opposite (h : Rep P U) (k : Rep (-P) V) (f : P ≠ 0)
    (d : Represents D (X ((2 : Nat) • P))) (nz : X ((2 : Nat) • P) ≠ 0) :
    Rep (0 : Points A) (xADD U V D) := by
  have a := h.finite f
  have b := k.finite (neg_ne_zero.mpr f)
  rw [X_neg] at b
  have num : X P ^ 2 - 1 ≠ 0 := by
    cases P with
    | zero => contradiction
    | some x y hp =>
      have hy : y ≠ 0 := fun e => nz (by rw [(two_y hp).mpr e]; rfl)
      intro e
      change x ^ 2 - 1 = 0 at e
      apply nz
      rw [double_eq hp hy, e]
      simp
  rw [add_formula a b, Rep, if_pos rfl]
  rw [pow_two] at num
  have factor := mul_ne_zero (mul_ne_zero (odd p) a.1) b.1
  exact ⟨mul_ne_zero d.1 (pow_ne_zero _ (mul_ne_zero factor num)), by simp⟩

theorem Rep.add (h : Rep P U) (k : Rep Q V)
    (d : Represents D (X (P - Q))) (nz : X (P - Q) ≠ 0) :
    Rep (P + Q) (xADD U V D) := by
  by_cases hp : P = 0
  · subst P
    rw [zero_sub, X_neg] at d nz
    rw [zero_add]
    exact add_zero_left h k d nz
  by_cases hq : Q = 0
  · subst Q
    rw [sub_zero] at d nz
    rw [add_zero, xADD_swap]
    exact add_zero_left k h d nz
  by_cases ne : X P = X Q
  · rcases (x_equal hp hq).mp ne with e | e
    · exact False.elim (nz (by rw [e, sub_self]; rfl))
    · have eq : Q = -P := by rw [e, neg_neg]
      subst Q
      rw [sub_neg_eq_add, ← two_smul ℕ] at d nz
      rw [add_neg_cancel]
      exact add_opposite h k hp d nz
  have fin : P + Q ≠ 0 := fun e => ne ((x_equal hp hq).mpr (Or.inr
    (eq_neg_of_add_eq_zero_left e)))
  rw [Rep, if_neg fin]
  exact xADD_correct (h.finite hp) (k.finite hq) ne (pair_roots hp hq ne) d nz

/-- One differential double-and-add, with the order determined by the current bit. -/
def step (M U : XZ p) (b : Bool) (r : XZ p × XZ p) : XZ p × XZ p :=
  if b then (xADD r.2 r.1 U, xDBL M r.2) else (xDBL M r.1, xADD r.1 r.2 U)

/-- Algorithm 4.87. Folding from the right consumes the highest bit first. -/
def registers (M U : XZ p) (n : Nat) : XZ p × XZ p :=
  n.bits.foldr (step M U) ((1, 0), U)

/-- Output register. -/
def ladder (M U : XZ p) (n : Nat) := (registers M U n).1

/-- Adjacent multiples in the two registers. -/
def Invariant (P : Points A) (n : Nat) (r : XZ p × XZ p) : Prop :=
  Rep (n • P) r.1 ∧ Rep ((n + 1) • P) r.2

theorem Invariant.next (reg : A ^ 2 ≠ 4) (cm : Constants A M)
    (d : Represents U (X P)) (nz : X P ≠ 0)
    {n : Nat} {r : XZ p × XZ p} (h : Invariant P n r) (b : Bool) :
    Invariant P (Nat.bit b n) (step M U b r) := by
  have eq : (n + 1) • P - n • P = P := by rw [succ_nsmul, add_sub_cancel_left]
  have add := h.2.add h.1 (D := U) (by rwa [eq]) (by rwa [eq])
  have sum : (n + 1) • P + n • P = (2 * n + 1) • P := by
    rw [← add_nsmul, show n + 1 + n = 2 * n + 1 by omega]
  rw [sum] at add
  cases b with
  | false =>
    rw [Nat.bit_false, step, if_neg (by decide), Invariant, xADD_swap]
    exact ⟨by rw [mul_smul]; exact h.1.double reg cm, add⟩
  | true =>
    rw [Nat.bit_true, step, if_pos rfl, Invariant]
    refine ⟨add, ?_⟩
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, mul_smul]
    exact h.2.double reg cm

theorem registers_correct (reg : A ^ 2 ≠ 4) (cm : Constants A M)
    (d : Represents U (X P)) (nz : X P ≠ 0) (n : Nat) :
    Invariant P n (registers M U n) := by
  have init : Invariant P 0 ((1, 0), U) := by
    have fin : P ≠ 0 := fun e => nz (by rw [e]; rfl)
    rw [Invariant, zero_nsmul, Nat.zero_add, one_smul, Rep, if_pos rfl, Rep, if_neg fin]
    exact ⟨⟨one_ne_zero, rfl⟩, d⟩
  induction n using Nat.binaryRecFromOne with
  | zero => exact init
  | one => exact init.next reg cm d nz true
  | bit b n hn ih =>
    rw [registers, Nat.bits_append_bit n b (fun e => (hn e).elim), List.foldr_cons]
    exact ih.next reg cm d nz b

theorem ladder_correct (reg : A ^ 2 ≠ 4) (cm : Constants A M)
    (d : Represents U (X P)) (nz : X P ≠ 0) (n : Nat) :
    Rep (n • P) (ladder M U n) := (registers_correct reg cm d nz n).1

end SQIsign.Hints
