module

public import Foundation.Isogeny.SIDH.Quotient
public import Foundation.SQIsign.Protocol
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# SQIsign v3.0 challenge quotients

Algorithms 3.19 and 3.24 start with a basis at two extra bits of precision.
The factor four is part of the kernel. This file proves its exact order,
the prime-degree chain specification and injectivity at the level of kernels.
-/

@[expose] public section

namespace SQIsign.Challenge

variable {E : Type} [AddCommGroup E] {n l : Nat}

private theorem reduce (x : E) (hx : n • x = 0) (hn : 0 < n) (a : ℤ) :
    (a % n).toNat • x = a • x := by
  have he := congrArg (fun t : ℤ => t • x) (Int.emod_add_mul_ediv a n)
  simp only [add_smul, mul_comm (n : ℤ), mul_smul, natCast_zsmul, hx, smul_zero,
    add_zero] at he
  rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact he

/-- Independence also detects relations with negative scalars. -/
theorem independent (B : SIDH.Basis E n) (hn : 0 < n) (a b : ℤ)
    (e : a • B.p + b • B.q = 0) : (n : ℤ) ∣ a ∧ (n : ℤ) ∣ b := by
  have h := B.independent (a % n).toNat (b % n).toNat
    (by rw [reduce B.p B.left hn, reduce B.q B.right hn, e])
  have lift (x : ℤ) (hx : n ∣ (x % n).toNat) : (n : ℤ) ∣ x := by
    have r := Int.natCast_dvd_natCast.mpr hx
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at r
    rw [← Int.emod_add_mul_ediv x n]
    exact dvd_add r (dvd_mul_right _ _)
  exact ⟨lift _ h.1, lift _ h.2⟩

/-- Kernel generator at the verification precision. -/
def generator (B : SIDH.Basis E (2 ^ (l + 2))) (c : BitVec l) :=
  (4 : Nat) • B.point c.toNat

theorem order (B : SIDH.Basis E (2 ^ (l + 2))) (c : BitVec l) :
    addOrderOf (generator B c) = 2 ^ l := by
  have fac : 2 ^ (l + 2) = 2 ^ l * 4 := pow_add _ _ _
  rw [generator, addOrderOf_nsmul_of_dvd (by decide : (4 : Nat) ≠ 0)
    (by rw [B.order, fac]; exact dvd_mul_left _ _), B.order, fac, Nat.mul_div_cancel _ (by decide)]

/-- Equality of cyclic kernels forces equality of the challenge words.
This statement deliberately makes no claim that the codomains are distinct. -/
theorem unique (B : SIDH.Basis E (2 ^ (l + 2))) (c d : BitVec l)
    (a : ℤ) (eq : generator B c = a • generator B d) : c = d := by
  have h : (4 * (1 - a) : ℤ) • B.p +
      (4 * (c.toNat - a * d.toNat) : ℤ) • B.q = 0 := by
    rw [← sub_eq_zero] at eq
    apply Eq.trans _ eq
    unfold generator SIDH.Basis.point
    module
  obtain ⟨u, v⟩ := independent B (by positivity) _ _ h
  have div : (↑(2 ^ (l + 2) : Nat) : ℤ) ∣ 4 * (c.toNat - (d.toNat : ℤ)) := by
    have aux := dvd_sub v (dvd_mul_of_dvd_left u (d.toNat : ℤ))
    rwa [show 4 * ((c.toNat : ℤ) - a * d.toNat) - 4 * (1 - a) * d.toNat =
        4 * (c.toNat - (d.toNat : ℤ)) by ring] at aux
  rw [show (2 ^ (l + 2) : Nat) = 4 * 2 ^ l by rw [pow_add, mul_comm]; rfl,
    Nat.cast_mul, Nat.cast_ofNat] at div
  have e := Int.modEq_iff_dvd.mpr (Int.dvd_of_mul_dvd_mul_left (by decide) div)
  unfold Int.ModEq at e
  rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt d.isLt, Nat.mod_eq_of_lt c.isLt] at e
  exact BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp e.symm)

variable {D : SIDH.Geometry} {X : D.Curve} (B : D.Backend)
  (basis : SIDH.Basis (D.Point X) (2 ^ (l + 2)))

/-- Evaluate the public challenge using the shared prime-isogeny chain. -/
def chain (c : BitVec l) := B.chain 2 l (generator basis c)

/-- The computed map has exactly the requested kernel. -/
theorem quotient (c : BitVec l) : D.Quotient (chain B basis c) (generator basis c) :=
  B.quotient Nat.prime_two l _ (order basis c)

/-- No two distinct challenge words produce the same kernel. -/
theorem injective (c d : BitVec l)
    (eq : ∀ z, (chain B basis c).push z = 0 ↔ (chain B basis d).push z = 0) : c = d := by
  obtain ⟨a, ha⟩ := ((quotient B basis d).kernel _).mp
    ((eq _).mp (quotient B basis c).kernel.kill)
  exact unique basis c d a ha

end SQIsign.Challenge
