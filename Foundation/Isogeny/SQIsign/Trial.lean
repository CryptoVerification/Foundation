module

public import Foundation.Isogeny.SQIsign.Primitive
import Mathlib.Tactic.Ring

/-!
# One trial of the odd direct branch of Algorithm 4.79

The input is a sampled lattice vector. The direct trial returns none on
zero, a failed norm test, or a request for the alternate generator.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny Deuring

def conjugated (v : Coeff) : Coeff :=
  let (a,b,c,d) := v
  (a+d,-b,-c,-d)

theorem bar_entry (p : Nat) [Modulus p] (v : Coeff) :
    bar (entry p v) = entry p (conjugated v) := by
  rcases v with ⟨a,b,c,d⟩
  apply Subtype.ext
  ext <;> simp [conjugated, bar, entry, embed] <;> ring

def quotientNorm (p n : Nat) (v : Coeff) := (norm p (embed p v)).num.toNat / n

variable {p n m M : Nat} [Modulus p] {x y : ℤ} {v w : Coeff}

theorem exact_quotient (ok : valid p n x y) (hn : 0 < n) (mem : entry p w ∈ inert p n x y) :
    norm p (entry p w).val = (n : ℚ) * quotientNorm p n w := by
  obtain ⟨k,hk⟩ := norm_divides (generator_divides ok) mem hn
  change norm p (embed p w) = _ at hk
  have pos : 0 ≤ (k : ℚ) := by
    apply nonneg_of_mul_nonneg_right _ (show (0 : ℚ) < n by exact_mod_cast hn)
    rw [← hk]
    unfold norm
    positivity
  have e : norm p (embed p w) = ((↑n*k : ℤ) : ℚ) := by push_cast; exact hk
  have h : 0 ≤ k := by exact_mod_cast pos
  change norm p (embed p w) = _
  rw [quotientNorm, e, Rat.num_intCast, Int.toNat_mul (by omega : (0 : ℤ) ≤ n) h, Int.toNat_natCast,
    Nat.mul_div_cancel_left _ hn]
  exact_mod_cast (congrArg (fun i : ℤ => (n : ℤ) * i) (Int.toNat_of_nonneg h).symm)

def trial (p n M : Nat) (v : Coeff) : Option (Coeff × Nat × ℤ × ℤ) := do
  let w ← primitive v
  let m := quotientNorm p n w
  if 0 < m ∧ Nat.gcd m M = 1 then
    let xy ← oddDirect m (conjugated w)
    return (w,m,xy)
  else none

/-- A successful direct trial determines the new presentation and
the entire integral translate. The input vector can use any basis. -/
theorem trial_spec {a b : ℤ} (ok : valid p n x y) (hn : 0 < n)
    (sample : entry p v ∈ inert p n x y) (cop : (content v).Coprime n)
    (run : trial p n M v = some (w,m,a,b)) :
    let β := entry p w
    content w = 1 ∧ β ∈ inert p n x y ∧ norm p β.val = (n : ℚ) * m ∧
    0 < m ∧ m.Coprime M ∧ valid p m a b ∧ pair (bar β) m = inert p m a b ∧
    ∀ z, z ∈ inert p m a b ↔ ∃ r ∈ inert p n x y, r * bar β = n • z := by
  simp only [trial, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨u,prim,step⟩ := run
  split_ifs at step with good
  obtain ⟨⟨a',b'⟩,out,eq⟩ := Option.bind_eq_some_iff.mp step
  cases eq
  have mem := primitive_mem prim cop sample
  have h := exact_quotient ok hn mem
  have validOut := odd_direct (p := p) good.1 (v := conjugated w) (by
    refine ⟨(n : order p), ?_⟩
    rw [← bar_entry, bar_bar, (scalar_norm (entry p w) (n*quotientNorm p n w)
      (by simpa using h)).1, Nat.cast_mul, nsmul_eq_mul, Nat.cast_comm]) out
  rw [← bar_entry] at validOut
  refine ⟨(primitive_spec prim).2, mem, h, good.1, good.2, validOut.1, validOut.2, ?_⟩
  rw [← validOut.2]
  exact equivalent_inert mem hn good.1 ⟨_,_,validOut⟩ h

end SQIsign.Quat
