module

public import Foundation.Isogeny.SQIsign.Base.Check
public import Foundation.Isogeny.SQIsign.Challenge
public import Foundation.Isogeny.Torsion.Full

/-!
# Transporting the public basis through odd degree maps

Precision reduction and transport along odd isogenies preserve independence.
On the target Montgomery curve the independent pair spans all rational
points of the required order dividing a power of two.
-/

@[expose] public section

namespace SQIsign.Base

open Isogeny Isogeny.Modulus Hints

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {f e d : Nat}

/-- Pass from precision f to precision e by the exact public power of two. -/
def restrict (B : SIDH.Basis G (2 ^ f)) (he : e ≤ f) : SIDH.Basis G (2 ^ e) :=
  let m := 2 ^ (f - e)
  have eq : 2 ^ e * m = 2 ^ f := by rw [← pow_add, Nat.add_sub_of_le he]
  { p := m • B.p
    q := m • B.q
    left := by rw [← mul_smul, eq, B.left]
    right := by rw [← mul_smul, eq, B.right]
    independent := by
      intro a b h
      rw [← mul_smul, ← mul_smul] at h
      have k := B.independent _ _ h
      rw [← eq] at k
      have hm : 0 < m := by unfold m; positivity
      exact ⟨Nat.dvd_of_mul_dvd_mul_right hm k.1, Nat.dvd_of_mul_dvd_mul_right hm k.2⟩ }

/-- A dual identity suffices on rational points, with no surjectivity requirement. -/
def transport (B : SIDH.Basis G (2 ^ e)) (φ : G →+ H) (dual : H →+ G)
    (odd : Odd d) (eq : ∀ x, dual (φ x) = d • x) : SIDH.Basis H (2 ^ e) where
  p := φ B.p
  q := φ B.q
  left := by rw [← map_nsmul, B.left, map_zero]
  right := by rw [← map_nsmul, B.right, map_zero]
  independent := by
    intro a b h
    have r := congrArg dual h
    rw [map_add, map_nsmul, map_nsmul, map_zero, eq, eq, ← mul_smul, ← mul_smul] at r
    have co := (Nat.coprime_two_left.mpr odd).pow_left e
    have v := B.independent _ _ r
    exact ⟨co.dvd_of_dvd_mul_right v.1, co.dvd_of_dvd_mul_right v.2⟩

variable {p : Nat} [Modulus p] {A : K p}

theorem complete (B : SIDH.Basis (Points A) (2 ^ f)) (P : Points A)
    (h : (2 ^ f : Nat) • P = 0) : ∃! z, Torsion.coordinates B z = P :=
  Torsion.full A (Modulus.odd p) B P h

/-- Complete image basis at any required precision. -/
theorem image (B : SIDH.Basis G (2 ^ f)) (he : e ≤ f)
    (φ : G →+ Points A) (dual : Points A →+ G) (odd : Odd d)
    (eq : ∀ x, dual (φ x) = d • x) (P : Points A) (h : (2 ^ e : Nat) • P = 0) :
    ∃! z, Torsion.coordinates (transport (restrict B he) φ dual odd eq) z = P :=
  complete _ _ h

end SQIsign.Base
