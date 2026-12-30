module

public import Foundation.Isogeny.SQIsign.Hints.Search
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Existence in the nonsquare branch of Algorithm 4.94

If every test failed, the two roots above each h(h+1) would encode
all p counters in the p-1 nonzero elements of the base field.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus

variable {p : Nat} [m : Modulus p]

/-- The conic y² = t²+c² has no point with y = 0 when c is nonzero. -/
private theorem unramified {c : ZMod p} (hc : c ≠ 0) (t : ZMod p) :
    t^2 + c^2 ≠ 0 := by
  intro e
  have eq : (t / c)^2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hc), neg_one_mul]
    exact eq_neg_of_add_eq_zero_left e
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one eq m.residue

theorem conic {a b c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) :
    ∃ h : ZMod p, ¬IsSquare ((a*(h*(h+1)) + b)^2 + c^2) := by
  by_contra! all
  let t (h : ZMod p) := a*(h*(h+1)) + b
  let r (h : ZMod p) := modular (t h ^ 2 + c ^ 2)
  let flip (h : ZMod p) := -1-h
  let y (h : ZMod p) := if h.val ≤ (flip h).val then r h else -r h
  let f (h : ZMod p) := y h + t h
  have product (h : ZMod p) : f h * (y h - t h) = c^2 := by
    have root : r h ^ 2 = t h ^ 2 + c ^ 2 := modular_sq (all h)
    rw [show f h = y h + t h from rfl, ← sq_sub_sq]
    unfold y
    split <;> simp [root]
  have nz (h : ZMod p) : f h ≠ 0 := by
    intro e
    have := product h
    rw [e, zero_mul] at this
    exact pow_ne_zero 2 hc this.symm
  have inj : Function.Injective f := by
    intro h k eq
    have minus := product h
    rw [eq] at minus
    have sub := mul_left_cancel₀ (nz k) (minus.trans (product k).symm)
    have add : y h + t h = y k + t k := eq
    have te : t h = t k := by
      apply mul_left_cancel₀ (two (p := p))
      linear_combination add - sub
    have ye : y h = y k := add_right_cancel (by rw [te] at add; exact add)
    have re : r h = r k := by unfold r; rw [te]
    have rn : r k ≠ 0 := by
      intro z
      have root : r k ^ 2 = t k ^ 2 + c ^ 2 := modular_sq (all k)
      rw [z, zero_pow (by decide : 2 ≠ 0)] at root
      exact unramified hc _ root.symm
    have sign : r k ≠ -r k := by
      intro he
      apply mul_ne_zero (two (p := p)) rn
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp he
    have e := mul_left_cancel₀ ha (add_right_cancel te)
    have rel : (h-k)*(h+k+1) = 0 := by linear_combination e
    rcases mul_eq_zero.mp rel with z | z
    · exact sub_eq_zero.mp z
    have fh : flip h = k := by unfold flip; linear_combination -z
    have fk : flip k = h := by unfold flip; linear_combination -z
    simp only [y, fh, fk, re] at ye
    apply ZMod.val_injective
    split_ifs at ye <;> first | omega | exact (sign ye).elim | exact (sign ye.symm).elim
  obtain ⟨h,e⟩ := Finite.surjective_of_injective inj 0
  exact nz h e

private theorem norm_formula (A : K p) (t : ZMod p) :
    norm A ^ 2 * norm (1 + base t * A ^ 2) =
      (norm A ^ 2 * t + (A.re ^ 2 - A.im ^ 2)) ^ 2 + (2*A.re*A.im)^2 := by
  rcases A with ⟨x,y⟩
  rw [sq, base_mul, show (1 : K p) = ⟨1,0⟩ from rfl]
  simp [norm]
  ring

private theorem pair_square {x y : K p} (hx : ¬IsSquare x) (hy : ¬IsSquare y) :
    IsSquare (x*y) := by
  by_contra h
  have eq := quadraticChar_neg_one_iff_not_isSquare.mpr h
  rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hx,
    quadraticChar_neg_one_iff_not_isSquare.mpr hy] at eq
  norm_num at eq

/-- No cardinality, supersingularity or character sum estimate on the curve is needed. -/
theorem nonsquare_witness {A : K p} (branch : flag A = false) :
    ∃ w, 0 < w ∧ w < p ∧ accepts A w = true := by
  have ns : ¬IsSquare A := fun h => Bool.eq_false_iff.mp branch ((flag_correct A).mpr h)
  have nz : A ≠ 0 := by rintro rfl; exact ns (by simp)
  have re : A.re ≠ 0 := by
    rcases A with ⟨x,y⟩
    change x ≠ 0
    rintro rfl
    exact ns (imaginary_square y)
  have im : A.im ≠ 0 := by
    rcases A with ⟨x,y⟩
    change y ≠ 0
    rintro rfl
    exact ns (base_square x)
  obtain ⟨h, bad⟩ := conic (b := A.re ^ 2 - A.im ^ 2) (pow_ne_zero 2 (norm_ne nz))
    (mul_ne_zero (mul_ne_zero two re) im)
  rw [← norm_formula] at bad
  have ne : ¬IsSquare (1 + base (h*(h+1)) * A ^ 2) :=
    fun s => bad ((IsSquare.sq _).mul ((square_iff _).mp s))
  have hn : h ≠ 0 := by rintro rfl; simp [base] at ne
  refine ⟨h.val, ZMod.val_pos.mpr hn, h.val_lt, ?_⟩
  simp only [accepts, branch, Bool.not_false, Bool.true_or, Bool.true_and, flag_correct,
    first, candidate, Bool.false_eq_true, if_false, affine, div_one, ZMod.natCast_zmod_val]
  have e : rhs A (base h * A) = base h * (A * (1 + base (h*(h+1)) * A ^ 2)) := by
    unfold rhs base
    rw [map_mul, map_add, map_one]
    ring
  rw [e]
  exact (base_square h).mul (pair_square ns ne)

theorem nonsquare_search {A : K p} (branch : flag A = false) :
    ∃ w, search A = some w := by
  obtain ⟨_,lo,hi,ok⟩ := nonsquare_witness branch
  exact found lo hi ok

end SQIsign.Hints
