module

public import Foundation.Isogeny.SQIsign.IdealNorm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd inert conversion, Algorithm 4.67

For integral coordinates (a,b,c,d), the standard coordinates with
denominator 2 are (2a+d,2b+c,c,d). The last four lines of the algorithm
apply when the last two components have invertible sum of squares.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny Deuring

variable {p n : Nat} [Modulus p]

/-- The two residues for the inverse t of twice the sum of squares. -/
def oddCoordinates (n : Nat) (a b c d t : ℤ) : ℤ × ℤ :=
  let A := 2*a+d
  let B := 2*b+c
  ((A*c+B*d)*t % n, (B*c-A*d-(c^2+d^2))*t % n)

private theorem reduce_pair {γ δ u v w r : order p}
    (move : u*γ = δ + v*n) (undo : w*u = 1 + r*n) : pair γ n = pair δ n := by
  have incl {α β : order p} (h : α ∈ pair β n) : pair α n ≤ pair β n := by
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact h
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply le_antisymm <;> apply incl <;> apply Submodule.mem_span_pair.mpr
  · refine ⟨w, w*v-r*γ, ?_⟩
    rw [smul_eq_mul, smul_eq_mul, sub_mul, ← add_sub_assoc, mul_assoc w v,
      ← mul_add, ← move, ← mul_assoc, undo, add_mul, one_mul, mul_assoc r,
      Nat.cast_comm, ← mul_assoc, add_sub_cancel_right]
  · exact ⟨u,-v, by rw [smul_eq_mul, smul_eq_mul, move, neg_mul, add_neg_cancel_right]⟩

theorem odd_pair {a b c d t k : ℤ} (inv : 2*(c^2+d^2)*t = 1 + n*k) :
    let xy := oddCoordinates n a b c d t
    pair (entry p (a,b,c,d)) n = inert p n xy.1 xy.2 := by
  let A := 2*a+d
  let B := 2*b+c
  let r := ((A*c+B*d)*t) / n
  let s := ((B*c-A*d-(c^2+d^2))*t) / n
  apply reduce_pair (u := entry p (2*t*c,-2*t*d,0,0)) (v := entry p (r,s,k,0))
    (w := entry p (c,d,0,0)) (r := entry p (k,0,0,0))
  · rw [entry_nat, entry_mul, entry_mul, generator, entry_add]
    apply congrArg (entry p)
    simp only [product, oddCoordinates, Int.emod_def, r, s, A, B, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by ring, by ring, by linear_combination inv, by ring⟩
  · have one : (1 : order p) = entry p (1,0,0,0) := by simpa using entry_nat p 1
    rw [entry_nat, entry_mul, entry_mul, one, entry_add]
    apply congrArg (entry p)
    simp only [product, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by linear_combination inv, by ring, by ring, by ring⟩

/-- Direct branch of 4.67. A failed invertibility check here still
allows the alternate generator in lines 4–10 of the full algorithm. -/
def oddDirect (n : Nat) (v : Coeff) : Option (ℤ × ℤ) :=
  let (a,b,c,d) := v
  let u := 2*(c^2+d^2)
  if Int.gcd u n = 1 then some (oddCoordinates n a b c d (Int.gcdA u n)) else none

theorem odd_direct {v : Coeff} {x y : ℤ} (hn : 0 < n)
    (normEq : ∃ t, entry p v * bar (entry p v) = n • t)
    (result : oddDirect n v = some (x,y)) :
    valid p n x y ∧ pair (entry p v) n = inert p n x y := by
  obtain ⟨a,b,c,d⟩ := v
  let u := 2*(c^2+d^2)
  simp only [oddDirect] at result
  split_ifs at result with inv
  · have e := Int.gcd_eq_gcd_ab u n
    rw [show Int.gcd u n = 1 from inv, Nat.cast_one] at e
    have eq := odd_pair (p := p) (a := a) (b := b) (c := c) (d := d) (n := n)
      (t := Int.gcdA u n) (k := -Int.gcdB u n) (by change u * _ = _; linear_combination -e)
    dsimp only at eq
    rw [Option.some.inj result] at eq
    refine ⟨?_,eq⟩
    have mem : generator p x y ∈ pair (entry p (a,b,c,d)) n := by
      rw [eq]
      exact Ideal.subset_span (Set.mem_insert _ _)
    obtain ⟨k,hk⟩ := norm_divides normEq mem hn
    rw [generator_norm] at hk
    exact ⟨k, by exact_mod_cast hk⟩

theorem direct_output {m : Nat} {β : order p} {v : Coeff} {xy : ℤ × ℤ}
    (hn : 0 < n) (h : norm p β.val = (m : ℚ) * n) (e : bar β = entry p v)
    (result : oddDirect n v = some xy) : Presented (pair (bar β) n) n := by
  obtain ⟨x,y⟩ := xy
  rw [e]
  refine ⟨x,y,odd_direct hn ?_ result⟩
  refine ⟨(m : order p), ?_⟩
  rw [← e, bar_bar, (scalar_norm β (m*n) (by simpa using h)).1,
    Nat.cast_mul, nsmul_eq_mul, Nat.cast_comm]

end SQIsign.Quat
