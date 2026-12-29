module

public import Foundation.Isogeny.SQIsign.Matrix
public import Foundation.Isogeny.SQIsign.Base.Precision

/-!
# The first change-of-basis matrix is automatically invertible

At the final nonzero layer the two columns are nonzero and distinct.
Over the two-element field this forces their determinant to be one.
-/

@[expose] public section

namespace SQIsign.Kani

open Isogeny

variable {e : Nat} {G : Type} [AddCommGroup G]

private theorem binary : ∀ a b c d : Fin 2, (a.val, c.val) ≠ (0, 0) →
    (b.val, d.val) ≠ (0, 0) → (a.val, c.val) ≠ (b.val, d.val) →
    (a.val * d.val) % 2 ≠ (b.val * c.val) % 2 := by decide

private theorem last {x : G} (h : (2 ^ (e + 1) : Nat) • x = 0) (a : Nat) :
    (2 ^ e : Nat) • a • x = (a % 2) • (2 ^ e : Nat) • x := by
  have k : 2 • (2 ^ e : Nat) • x = 0 := by rw [← mul_smul, ← pow_succ', h]
  rw [Torsion.reduce_scalar k, smul_comm]

private theorem parity (m : Matrix (e + 1))
    (h : ((m 0).toNat % 2 * ((m 3).toNat % 2)) % 2 ≠
      ((m 1).toNat % 2 * ((m 2).toNat % 2)) % 2) : Odd (det m).val := by
  have eq : det m + value m 1 * value m 2 = value m 0 * value m 3 := sub_add_cancel _ _
  have v := congrArg (fun z => z.val % 2) eq
  have dvd : 2 ∣ 2 ^ (e + 1) := dvd_pow_self _ (Nat.succ_ne_zero _)
  simp only [ZMod.val_add, ZMod.val_mul, Nat.mod_mod_of_dvd _ dvd] at v
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd, Nat.mul_mod _ _ 2] at v
  have f (i : Fin 4) : (value m i).val = (m i).toNat := by
    rw [value, ZMod.val_natCast, Nat.mod_eq_of_lt (m i).isLt]
  simp only [f] at v
  rw [← Nat.mul_mod, ← Nat.mul_mod] at h
  rw [Nat.odd_iff]
  by_contra ne
  have k : (det m).val % 2 = 0 := by omega
  rw [k, zero_add, Nat.mod_mod, ← Nat.mul_mod] at v
  exact h v.symm

/-- Nonzero and distinct columns at the final layer force a unit determinant. -/
theorem unit_of_top (Y : G × G) (hy : Bounded (e + 1) Y) (m : Matrix (e + 1))
    (l : (2 ^ e : Nat) • (act Y m).1 ≠ 0) (r : (2 ^ e : Nat) • (act Y m).2 ≠ 0)
    (ne : (2 ^ e : Nat) • (act Y m).1 ≠ (2 ^ e : Nat) • (act Y m).2) :
    Odd (det m).val := by
  have a : (2 ^ (e + 1) : Nat) • Y.1 = 0 := congrArg Prod.fst hy
  have b : (2 ^ (e + 1) : Nat) • Y.2 = 0 := congrArg Prod.snd hy
  simp only [act, smul_add, last a, last b] at l r ne
  let t (i : Fin 4) : Fin 2 := ⟨(m i).toNat % 2, Nat.mod_lt _ (by decide)⟩
  apply parity
  apply binary (t 0) (t 1) (t 2) (t 3)
  all_goals
    intro h
    simp only [t, Prod.mk.injEq] at h
    simp [h.1, h.2] at l r ne

/-- An independent pair remains distinct and nonzero at the last layer. -/
theorem separated (B : SIDH.Basis G (2 ^ (e + 1))) :
    (2 ^ e : Nat) • B.p ≠ 0 ∧ (2 ^ e : Nat) • B.q ≠ 0 ∧
      (2 ^ e : Nat) • B.p ≠ (2 ^ e : Nat) • B.q := by
  have nd : ¬ 2 ^ (e + 1) ∣ 2 ^ e := by
    intro h
    have v := Nat.le_of_dvd (by positivity) h
    rw [pow_succ] at v
    have pos : 0 < (2 : Nat) ^ e := by positivity
    omega
  refine ⟨fun h => nd (B.independent _ 0 (by rw [zero_smul, add_zero, h])).1,
    fun h => nd (B.independent 0 _ (by rw [zero_smul, zero_add, h])).2, ?_⟩
  intro h
  apply nd
  apply (B.independent (2 ^ e) (2 ^ e) _).1
  rw [h, ← add_smul, ← two_mul, ← pow_succ', B.right]

end SQIsign.Kani
