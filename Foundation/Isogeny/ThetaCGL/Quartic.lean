module

public import Foundation.Isogeny.ThetaCGL.FourthRoot

/-!
# Refinement of a fourth-root step by two square-root steps

The bit translation tracks the scale of the degree-two implementation.
This avoids assuming that the fourth-root convention commutes with a
change of representative.
-/

@[expose] public section

namespace ThetaCGL.Quartic

variable {F : Type} [Field F] [DecidableEq F]

/-- Change in projective scale over a block. -/
def multiplier (u : Point F) : F := 4 * plus u * u.1

/-- Scale of the degree-two evaluator relative to the degree-four one. -/
def update (t : Point F) (c : F) : F := multiplier (scale c t) * c

/-- First sign for the two square roots. -/
def first (root : F → F) (i : F) (t : Point F) (c : F) (b : Block) : Bool :=
  let r := c * branch i (root (radicand t)) b
  decide (square root (radicand (scale c t)) ≠ r ^ 2)

/-- Intermediate state of the degree-two implementation. -/
def middle (root : F → F) (i : F) (t : Point F) (c : F) (b : Block) : Point F :=
  ThetaCGL.step (square root) (scale c t) (first root i t c b)

/-- Second sign, using the prescribed fourth root and the scale. -/
def second (root : F → F) (i : F) (t : Point F) (c : F) (b : Block) : Bool :=
  let r := c * branch i (root (radicand t)) b
  decide (square root (radicand (middle root i t c b)) ≠ multiplier (scale c t) * r)

/-- Translate each input block into its two degree-two choices. -/
def translate (root : F → F) (i : F) (t : Point F) (c : F) : List Block → List Bool
  | [] => []
  | b :: bs => first root i t c b :: second root i t c b ::
    translate root i (step root i t b) (update t c) bs

theorem length (root : F → F) (i : F) (t : Point F) (c : F) (m : List Block) :
    (translate root i t c m).length = 2 * m.length := by
  induction m generalizing t c with
  | nil => rfl
  | cons b bs ih => simp only [translate, List.length_cons, ih]; omega

private theorem choose {x y : F} (h : x ^ 2 = y ^ 2) :
    (if decide (x ≠ y) then -x else x) = y := by
  by_cases e : x = y
  · simp [e]
  · have eq := (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left e
    rw [if_pos (decide_eq_true e), eq, neg_neg]

omit [DecidableEq F] in
private theorem identities {u : Point F} {r : F} (hr : r ^ 4 = radicand u) :
    let v := (plus u + r ^ 2, plus u - r ^ 2)
    plus v = multiplier u * u.1 ∧ radicand v = (multiplier u * r) ^ 2 := by
  intro v
  have a : plus v = multiplier u * u.1 := by
    change (plus u + r ^ 2) ^ 2 + (plus u - r ^ 2) ^ 2 = _
    rw [multiplier]
    have h : plus u + minus u = 2 * u.1 ^ 2 := by rw [plus, minus]; ring
    calc
      _ = 2 * (plus u ^ 2 + r ^ 4) := by ring
      _ = 2 * plus u * (plus u + minus u) := by rw [hr, radicand]; ring
      _ = _ := by rw [h]; ring
  have d : minus v = 4 * plus u * r ^ 2 := by
    change (plus u + r ^ 2) ^ 2 - (plus u - r ^ 2) ^ 2 = _
    ring
  refine ⟨a, ?_⟩
  rw [radicand, a, d, multiplier]
  ring

variable [Fintype F] {root : F → F} {i c s : F} {t : Point F}

omit [DecidableEq F] [Fintype F] in
private theorem nonzero (odd : (2 : F) ≠ 0) (hc : c ≠ 0) (h : Regular t) :
    update t c ≠ 0 := by
  have hu := (regular_scale hc t).mpr h
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero _ odd
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hu.2.2.1) hu.1) hc

namespace Parameters

variable (Q : Parameters root i)
include Q

/-- Equality in homogeneous coordinates, with an explicit nonzero scalar. -/
theorem pair (ok : State t s) (hc : c ≠ 0) (b : Block) :
    ThetaCGL.step (square root) (middle root i t c b) (second root i t c b) =
      scale (update t c) (step root i t b) := by
  let r := c * branch i (root (radicand t)) b
  have hr : r ^ 4 = radicand (scale c t) := by
    rw [rad_scale]
    unfold r
    rw [mul_pow, branch_power Q.imag, Q.fourth ok]
  have start := (state_scale hc).mpr ok
  have mid := Q.binary.next start (first root i t c b)
  have e : middle root i t c b =
      (plus (scale c t) + r ^ 2, plus (scale c t) - r ^ 2) := by
    have h : square root (radicand (scale c t)) ^ 2 = (r ^ 2) ^ 2 := by
      rw [Q.binary.square start, ← pow_mul, hr]
    unfold middle ThetaCGL.step first
    dsimp only
    rw [choose h]
  have eq := identities hr
  dsimp only at eq
  rw [← e] at eq
  have h : square root (radicand (middle root i t c b)) ^ 2 =
      (multiplier (scale c t) * r) ^ 2 := (Q.binary.square mid).trans eq.2
  unfold ThetaCGL.step second
  dsimp only
  rw [choose h, eq.1]
  simp only [r, scale, step, update]
  congr 1 <;> ring

theorem next (ok : State t s) (hc : c ≠ 0) (b : Block) :
    ∃ s', State (step root i t b) s' := by
  have start := (state_scale hc).mpr ok
  have mid := Q.binary.next start (first root i t c b)
  have last := Q.binary.next mid (second root i t c b)
  rw [show ThetaCGL.step (square root) (scale c t) (first root i t c b) =
    middle root i t c b from rfl, Q.pair ok hc b] at last
  exact ⟨_, (state_scale (nonzero Q.binary.nonzero hc ok.1)).mp last⟩

theorem block (ok : State t s) (hc : c ≠ 0) {b d : Block}
    (x : first root i t c b = first root i t c d)
    (y : second root i t c b = second root i t c d) : b = d := by
  have eq := Q.pair ok hc b
  have e : middle root i t c b = middle root i t c d := by rw [middle, middle, x]
  rw [e, y, Q.pair ok hc d] at eq
  have ne := nonzero Q.binary.nonzero hc ok.1
  exact Q.step_injective ok (Prod.ext (mul_left_cancel₀ ne (congrArg Prod.fst eq.symm))
    (mul_left_cancel₀ ne (congrArg Prod.snd eq.symm)))

theorem injective (ok : State t s) (hc : c ≠ 0) :
    Function.Injective (translate root i t c) := by
  intro m
  induction m generalizing t s c with
  | nil => intro n h; cases n <;> simp_all only [translate, reduceCtorEq]
  | cons b bs ih =>
    intro n h
    cases n with
    | nil => contradiction
    | cons d ds =>
      rw [translate, translate, List.cons.injEq, List.cons.injEq] at h
      obtain rfl := Q.block ok hc h.1 h.2.1
      obtain ⟨_, v⟩ := Q.next ok hc b
      rw [ih v (nonzero Q.binary.nonzero hc ok.1) h.2.2]

theorem refinement (ok : State t s) (hc : c ≠ 0) (m : List Block) :
    ThetaCGL.hash (square root) (scale c t) (translate root i t c m) = hash root i t m := by
  induction m generalizing t s c with
  | nil => exact normalize_scale hc t
  | cons b bs ih =>
    obtain ⟨_, v⟩ := Q.next ok hc b
    rw [translate]
    change ThetaCGL.hash (square root)
      (ThetaCGL.step (square root) (middle root i t c b) (second root i t c b))
      (translate root i (step root i t b) (update t c) bs) = _
    rw [Q.pair ok hc b]
    exact ih v (nonzero Q.binary.nonzero hc ok.1)

theorem denominator (ok : State t s) (m : List Block) : (run root i t m).1 ≠ 0 := by
  induction m generalizing t s with
  | nil => exact ok.1.1
  | cons b bs ih =>
    obtain ⟨_, v⟩ := Q.next ok one_ne_zero b
    exact ih v

end Parameters
end ThetaCGL.Quartic
