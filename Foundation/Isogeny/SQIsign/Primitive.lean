module

public import Foundation.Isogeny.SQIsign.Odd
public import Foundation.Isogeny.SQIsign.Sampling

/-!
# Removing content in Algorithm 4.45

Division is in the integral basis of Table 3. We reject the zero vector
explicitly and separate primitivity in the order from ideal membership.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny Deuring

def content (v : Coeff) : Nat :=
  let (a,b,c,d) := v
  Nat.gcd (Int.gcd a b) (Int.gcd c d)

def primitive (v : Coeff) : Option Coeff :=
  let g := (content v : ℤ)
  if g = 0 then none else some (v.1/g, v.2.1/g, v.2.2.1/g, v.2.2.2/g)

theorem primitive_none (v : Coeff) : primitive v = none ↔ v = 0 := by
  rcases v with ⟨a,b,c,d⟩
  simp [primitive, content, Int.gcd, Prod.mk_eq_zero]

theorem content_smul (g : Nat) (w : Coeff) : content (g • w) = g * content w := by
  rcases w with ⟨a,b,c,d⟩
  simp [content, Int.gcd_mul_left, Nat.gcd_mul_left]

theorem primitive_spec {v w : Coeff} (h : primitive v = some w) :
    v = content v • w ∧ content w = 1 := by
  rcases v with ⟨a,b,c,d⟩
  let g := content (a,b,c,d)
  simp only [primitive] at h
  split_ifs at h with z
  have left : (g : ℤ) ∣ Int.gcd a b := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have right : (g : ℤ) ∣ Int.gcd c d := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  have eq : (a,b,c,d) = g • w := by
    rw [← Option.some.inj h]
    simp only [Prod.smul_mk, nsmul_eq_mul, Prod.mk.injEq]
    exact ⟨(Int.mul_ediv_cancel' (left.trans (Int.gcd_dvd_left _ _))).symm,
      (Int.mul_ediv_cancel' (left.trans (Int.gcd_dvd_right _ _))).symm,
      (Int.mul_ediv_cancel' (right.trans (Int.gcd_dvd_left _ _))).symm,
      (Int.mul_ediv_cancel' (right.trans (Int.gcd_dvd_right _ _))).symm⟩
  refine ⟨eq,?_⟩
  have pos : 0 < g := Nat.pos_of_ne_zero fun e => z (by change (g : ℤ) = 0; rw [e]; rfl)
  apply Nat.mul_left_cancel pos
  rw [← content_smul, mul_one, ← eq]

variable {p n : Nat} [Modulus p]

theorem primitive_mem {v w : Coeff} {γ : order p} (h : primitive v = some w)
    (cop : (content v).Coprime n) (mem : entry p v ∈ pair γ n) :
    entry p w ∈ pair γ n := by
  apply cancel_ideal _ cop
  · have eq : entry p v = content v • entry p w := by
      change coordinates p v = content v • coordinates p w
      rw [← map_nsmul, ← (primitive_spec h).1]
    rwa [← eq]
  · rw [nsmul_eq_mul, Nat.cast_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _
      (Set.mem_singleton _)))

end SQIsign.Quat
