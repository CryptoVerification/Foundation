module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.Abel

/-!
# Cyclic kernels in a coprime torsion square

The arguments concern only correctness of honest quotient operations. SIDH
and SIKE have been withdrawn from practical use (SIKE specification, ch. 0).
-/

@[expose] public section

namespace SIDH

variable {E F K : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup K]

/-- A cyclic kernel described without an enumeration. -/
def Cyclic (f : E →+ F) (p : E) := ∀ z, f z = 0 ↔ ∃ a : ℤ, z = a • p

theorem Cyclic.kill {f : E →+ F} {p : E} (hf : Cyclic f p) : f p = 0 :=
  (hf p).mpr ⟨1, by simp⟩

theorem Cyclic.neg {f : E →+ F} {p : E} (hf : Cyclic f p) : Cyclic f (-p) := by
  intro z
  rw [hf]
  constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨-a, by simp⟩

/-- The second quotient kills precisely the images of multiples of q. -/
theorem joint {f : E →+ F} {g : F →+ K} {p q : E} (hf : Cyclic f p)
    (hg : Cyclic g (f q)) (z : E) :
    g (f z) = 0 ↔ ∃ a b : ℤ, z = a • p + b • q := by
  rw [hg]
  constructor
  · rintro ⟨b, h⟩
    have e : f (z - b • q) = 0 := by rw [map_sub, map_zsmul, h, sub_self]
    obtain ⟨a, ha⟩ := (hf _).mp e
    exact ⟨a, b, sub_eq_iff_eq_add.mp ha⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨b, by simp [hf.kill]⟩

/-- Removing one layer of a prime-power kernel and then its remainder
is exactly the original cyclic quotient on points. -/
theorem layer {f : E →+ F} {g : F →+ K} {p : E} {n : Nat}
    (hf : Cyclic f (n • p)) (hg : Cyclic g (f p)) : Cyclic (g.comp f) p := by
  intro z
  rw [AddMonoidHom.comp_apply, joint hf hg]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a * n + b, by rw [add_smul, mul_smul, natCast_zsmul]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨0, a, by simp⟩

/-- Orders of the opposite torsion points survive each public quotient. -/
theorem coprime {f : E →+ F} {p q : E} (hf : Cyclic f p)
    (h : Nat.Coprime (addOrderOf q) (addOrderOf p)) :
    addOrderOf (f q) = addOrderOf q := by
  refine Nat.dvd_antisymm (addOrderOf_map_dvd f q) (h.dvd_of_dvd_mul_left ?_)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul]
  have zero : f (addOrderOf (f q) • q) = 0 := by rw [map_nsmul, addOrderOf_nsmul_eq_zero]
  obtain ⟨a, ha⟩ := (hf _).mp zero
  rw [ha, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]

/-- An independent pair of points in the n-torsion. -/
structure Basis (E : Type) [AddCommGroup E] (n : Nat) where
  /-- First component. -/
  p : E
  /-- Second component. -/
  q : E
  /-- Torsion of the first point. -/
  left : n • p = 0
  /-- Torsion of the second point. -/
  right : n • q = 0
  /-- Independence up to the public modulus. -/
  independent : ∀ a b : Nat, a • p + b • q = 0 → n ∣ a ∧ n ∣ b

namespace Basis

variable {n : Nat} (B : Basis E n)

/-- A secret coefficient selects one cyclic subgroup. -/
def point (s : Nat) := B.p + s • B.q

theorem order (s : Nat) : addOrderOf (B.point s) = n := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, point, smul_add, B.left, smul_comm, B.right]
    simp
  · have h := addOrderOf_nsmul_eq_zero (B.point s)
    generalize addOrderOf (B.point s) = a at *
    rw [point, smul_add, ← mul_smul] at h
    exact (B.independent a _ h).1

end Basis
end SIDH
