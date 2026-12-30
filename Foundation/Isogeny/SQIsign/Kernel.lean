module

public import Foundation.Isogeny.SQIsign.Diamond
import Mathlib.Data.Int.GCD

/-!
# Exact kernel of the verification map

The response degree q is odd and the sum q+d is a power of two. Bézout
on these degrees identifies the entire kernel, including the reverse
inclusion. Point-counting or an assumed size for a surface kernel is unnecessary.
-/

@[expose] public section

namespace SQIsign.Kani.Diamond

variable {C A B T : Type} [AddCommGroup C] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] {q d : Nat} (K : Diamond C A B T q d)

theorem lift_mem (x : A) (hx : (q + d) • x = 0) : K.verify (K.lift x) = 0 := by
  rw [K.lift_eq, K.verify_sign]
  exact Prod.ext hx (show (q + d) • (0 : T) = 0 from smul_zero _)

theorem torsion (z : C × B) (h : K.verify z = 0) : (q + d) • z = 0 := by
  rw [← K.sign_verify, h, map_zero]

theorem scale (z : C × B) (h : K.verify z = 0) : K.lift (K.φ.map z.1) = q • z := by
  have e : K.α.map z.1 = K.β.dual z.2 :=
    (sub_eq_zero.mp (congrArg Prod.snd h)).symm
  apply Prod.ext
  · exact K.φ.left _
  · change K.ψ.map (K.φ.map z.1) = q • z.2
    rw [K.commutes, e, K.β.right]

private theorem cancel {X : Type} [AddCommGroup X] {m : Nat}
    (h : Nat.Coprime q m) (z : X) (hz : m • z = 0) :
    Nat.gcdA q m • (q • z) = z := by
  have e := congrArg (fun k : ℤ => k • z) (Nat.gcd_eq_gcd_ab q m)
  rw [h.gcd_eq_one, Nat.cast_one, one_smul, add_smul, mul_comm (q : ℤ),
    mul_comm (m : ℤ), mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hz,
    smul_zero, add_zero] at e
  exact e.symm

/-- Each element of the kernel comes from a commitment torsion point. -/
theorem kernel (co : Nat.Coprime q (q + d)) (z : C × B) :
    K.verify z = 0 ↔ ∃ a : A, (q + d) • a = 0 ∧ K.lift a = z := by
  constructor
  · intro h
    have zero := K.torsion z h
    refine ⟨Nat.gcdA q (q + d) • K.φ.map z.1, ?_, ?_⟩
    · have he : (q + d) • z.1 = 0 := congrArg Prod.fst zero
      rw [smul_comm, ← map_nsmul, he, map_zero, smul_zero]
    · rw [map_zsmul, K.scale z h, cancel co z zero]
  · rintro ⟨a, ha, rfl⟩
    exact K.lift_mem a ha

/-- A padded basis spans all required points after multiplying by four. -/
structure Spans (n : Nat) (P Q : A) : Prop where
  /-- Both images are killed by n. -/
  left : n • ((4 : Nat) • P) = 0
  /-- Second coordinate. -/
  right : n • ((4 : Nat) • Q) = 0
  /-- Generation of the n-torsion. -/
  all : ∀ x : A, n • x = 0 → ∃ i j : ℤ, x = i • ((4 : Nat) • P) + j • ((4 : Nat) • Q)

/-- The exact two generators consumed by the product-isogeny chain. -/
theorem generators {e : Nat} (sum : q + d = 2 ^ e) (odd : Odd q) {P Q : A}
    (basis : Spans (2 ^ e) P Q) (z : C × B) :
    K.verify z = 0 ↔ ∃ i j : ℤ,
      z = i • ((4 : Nat) • K.lift P) + j • ((4 : Nat) • K.lift Q) := by
  have co : Nat.Coprime q (q + d) := by
    rw [sum]
    exact (Nat.coprime_two_right.mpr odd).pow_right e
  rw [K.kernel co, sum]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, j, rfl⟩ := basis.all _ ha
    exact ⟨i, j, by simp only [map_add, map_zsmul, map_nsmul]⟩
  · rintro ⟨i, j, rfl⟩
    refine ⟨i • ((4 : Nat) • P) + j • ((4 : Nat) • Q), ?_, ?_⟩
    · rw [smul_add, smul_comm (2 ^ e : Nat) i, smul_comm (2 ^ e : Nat) j,
        basis.left, basis.right, smul_zero, smul_zero, add_zero]
    · simp only [map_add, map_zsmul, map_nsmul]

end SQIsign.Kani.Diamond
