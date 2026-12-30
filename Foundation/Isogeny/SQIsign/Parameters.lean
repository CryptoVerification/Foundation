module

public import Foundation.Isogeny.CSIDH.Primality
public import Foundation.SQIsign.Protocol

/-!
# SQIsign v3.0 public characteristics and torsion precision

The certificates are evaluated in Lean's kernel using arithmetic in a
quadratic algebra. No primality oracle is used.
-/

@[expose] public section

namespace SQIsign.Parameters

/-- Available two-power exponent and odd cofactor in the public parameters. -/
structure Valid (s : Parameters) (f c : Nat) : Prop where
  /-- Field characteristic. -/
  prime : s.p.Prime
  /-- Cofactor is odd. -/
  odd : Odd c
  /-- Exact public factorization. -/
  factor : s.p + 1 = c * 2 ^ f
  /-- Required for challenge generation. -/
  challenge : s.bits + 2 ≤ f
  /-- Required for response verification. -/
  response : s.exponent + 2 ≤ f

private def witness (s : Parameters) (a b : Nat) : Nat × Nat :=
  let u := (b * s.p + 1) / (a*a + 1)
  ((a*a - 1)*u % s.p, 2*a*u % s.p)

private theorem complete {p f a l : Nat} (h : p + 1 = a * 2 ^ f) (hl : l.Prime)
    (div : l ∣ p + 1) : l = 2 ∨ l ∣ a := by
  rw [h] at div
  rcases hl.dvd_mul.mp div with u | u
  · exact .inr u
  exact .inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow u))

set_option maxRecDepth 12000 in
/-- Category I, Chapter 5. -/
theorem validI : Valid levelI 324 3 := by
  have h : levelI.p + 1 = 3 * 2 ^ 324 := by decide +kernel
  refine ⟨?_, ⟨1, rfl⟩, h, by decide, by decide⟩
  apply CSIDH.Certificate.prime 1 326 (witness levelI 2 2) [2, 3]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro l hl d
    rcases complete h hl d with rfl | u
    · simp
    simp [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp u]
  all_goals decide +kernel

set_option maxRecDepth 12000 in
/-- Category III, Chapter 5. -/
theorem validIII : Valid levelIII 500 27 := by
  have h : levelIII.p + 1 = 27 * 2 ^ 500 := by decide +kernel
  refine ⟨?_, ⟨13, rfl⟩, h, by decide, by decide⟩
  apply CSIDH.Certificate.prime 1 505 (witness levelIII 4 14) [2, 3]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro l hl d
    rcases complete h hl d with rfl | u
    · simp
    have hd := hl.dvd_of_dvd_pow (show l ∣ 3 ^ 3 from u)
    simp [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp hd]
  all_goals decide +kernel

set_option maxRecDepth 12000 in
/-- Category V, Chapter 5. -/
theorem validV : Valid levelV 664 17 := by
  have h : levelV.p + 1 = 17 * 2 ^ 664 := by decide +kernel
  refine ⟨?_, ⟨8, rfl⟩, h, by decide, by decide⟩
  apply CSIDH.Certificate.prime 1 669 (witness levelV 5 7) [2, 17]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro l hl d
    rcases complete h hl d with rfl | u
    · simp
    simp [(Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 17)).mp u]
  all_goals decide +kernel

end SQIsign.Parameters
