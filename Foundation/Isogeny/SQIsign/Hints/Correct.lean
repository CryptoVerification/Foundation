module

public import Foundation.Isogeny.SQIsign.Hints.Algorithm
public import Foundation.Isogeny.SQIsign.Challenge

/-!
# Correctness of the SQIsign basis hints

An honest byte reconstructs the full encoded basis, or the specified
lower-precision basis with the same relative sign. An arbitrary lift
of the decoded triple changes only a simultaneous sign. The challenge
generator has exact order and avoids the marked terminal point.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus

variable {p : Nat} [Modulus p] {A : K p} {e n : Nat} {T : Triple p}

theorem Represents.unique {P : XZ p} {x y : K p} (h : Represents P x)
    (k : Represents P y) : x = y := mul_right_cancel₀ h.1 (h.2.symm.trans k.2)

theorem Encodes.unique {B C : SIDH.Basis (Points A) n}
    (b : Encodes T B) (c : Encodes T C) (large : 1 < n) :
    (B.p = C.p ∧ B.q = C.q) ∨ (B.p = -C.p ∧ B.q = -C.q) := by
  apply SIDH.simultaneous
  · exact (x_equal (order_nonzero (by rwa [first_order]))
      (order_nonzero (by rwa [first_order]))).mp (b.1.unique c.1)
  · exact (x_equal (order_nonzero (by rwa [B.second]))
      (order_nonzero (by rwa [C.second]))).mp (b.2.1.unique c.2.1)
  · exact (x_equal (order_nonzero (by rwa [B.diff (by omega)]))
      (order_nonzero (by rwa [C.diff (by omega)]))).mp (b.2.2.unique c.2.2)

/-- A checked x-only basis at exactly e bits of precision. -/
structure Certified (reg : A ^ 2 ≠ 4) (T : Triple p)
    (B : SIDH.Basis (Points A) (2 ^ e)) : Prop where
  /-- Positive precision. -/
  positive : 0 < e
  /-- The three coordinates are those of the public basis and its difference. -/
  encodes : Encodes T B
  /-- The terminal point of the second generator has x-coordinate zero. -/
  marked_second : (2 ^ (e - 1) : Nat) • B.q = marked reg

namespace Certified

variable {reg : A ^ 2 ≠ 4} {B : SIDH.Basis (Points A) (2 ^ e)}
variable (ok : Certified reg T B)
include ok

theorem unique {C : SIDH.Basis (Points A) (2 ^ e)} (c : Encodes T C) :
    (B.p = C.p ∧ B.q = C.q) ∨ (B.p = -C.p ∧ B.q = -C.q) :=
  ok.encodes.unique c (one_lt_pow₀ (by decide) ok.positive.ne')

theorem avoids (s : Nat) : (2 ^ (e - 1) : Nat) • B.point s ≠ marked reg := by
  intro h
  let a := 2 ^ (e - 1)
  have f : 2 ^ e = 2 * a := by
    unfold a
    rw [← pow_succ', Nat.sub_add_cancel ok.positive]
  have rel : a • B.p + (a * s + a) • B.q = 0 := by
    rw [add_nsmul, ← add_assoc, mul_smul, ← nsmul_add]
    change a • B.point s + a • B.q = 0
    rw [show a • B.point s = marked reg from h, show a • B.q = marked reg from ok.marked_second,
      ← two_smul ℕ, marked_order]
  have dvd := (B.independent _ _ rel).1
  have pos : 0 < a := by unfold a; positivity
  exact (not_le.mpr (show a < 2 ^ e by omega)) (Nat.le_of_dvd pos dvd)

theorem avoids_x (s : Nat) : X ((2 ^ (e - 1) : Nat) • B.point s) ≠ 0 := by
  have fin : (2 ^ (e - 1) : Nat) • B.point s ≠ 0 := by
    rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, B.order]
    exact Nat.not_dvd_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by decide) (Nat.sub_lt ok.positive (by decide)))
  exact fun eq => ok.avoids s (x_zero reg fin eq)

end Certified

/-- The generator used by Algorithms 3.19 and 3.24. -/
theorem challenge {reg : A ^ 2 ≠ 4} {B : SIDH.Basis (Points A) (2 ^ (e + 2))}
    (ok : Certified reg T B) (s : BitVec e) (pos : 0 < e) :
    addOrderOf (Challenge.generator B s) = 2 ^ e ∧
      X ((2 ^ (e - 1) : Nat) • Challenge.generator B s) ≠ 0 := by
  refine ⟨Challenge.order B s, ?_⟩
  have eq : 2 ^ (e - 1) * 4 = 2 ^ (e + 2 - 1) := by
    rw [show e + 2 - 1 = e - 1 + 2 by omega, pow_add]
    rfl
  rw [Challenge.generator, ← mul_smul, eq]
  exact ok.avoids_x _

/-- Agreement after reducing the first basis to t bits. -/
def Compatible (reg : A ^ 2 ≠ 4) (e t : Nat) (U V : Triple p) : Prop :=
  ∃ (B : SIDH.Basis (Points A) (2 ^ e)) (C : SIDH.Basis (Points A) (2 ^ t)),
    Certified reg U B ∧ Certified reg V C ∧
      lower e t • B.p = C.p ∧ lower e t • B.q = C.q

namespace Ready

variable {k c h j i : Nat} (H : Ready A k c h)
include H

/-- No adjustment requested. Both sides obtain the very same projective triple. -/
theorem exact (le : j ≤ k) :
    ∃ (U : Triple p) (v : Wire.Hint) (B : SIDH.Basis (Points A) (2 ^ (j + 1))),
      toHint A (j + 1) 0 = some (U, v) ∧ fromHint A (j + 1) v = some U ∧
      fromBytes A (j + 1) (Wire.hint.write v) = some U ∧ Certified H.group.regular U B := by
  obtain ⟨b, view⟩ := H.direct le
  exact ⟨_, _, H.result le b, by simpa [adapt] using H.signer (j + 1) 0,
    H.verifier _, H.bytes _, Nat.succ_pos _, view.encodes _, H.marked_second le b⟩

/-- The sign adjustment and actual byte decoding agree at every lower precision. -/
theorem reduced (le : j ≤ k) (lt : i < j) :
    ∃ (U V : Triple p) (v : Wire.Hint),
      toHint A (j + 1) (i + 1) = some (U, v) ∧ fromHint A (i + 1) v = some V ∧
      fromBytes A (i + 1) (Wire.hint.write v) = some V ∧
      Compatible H.group.regular (j + 1) (i + 1) U V := by
  obtain ⟨b, view, read⟩ := H.adjusted le lt
  have lo := lt.le.trans le
  refine ⟨_, _, _, H.signer _ _, H.verifier _, H.bytes _, H.result le b, H.result lo b,
    ⟨Nat.succ_pos _, view.encodes _, H.marked_second le b⟩,
    ⟨Nat.succ_pos _, read.encodes _, H.marked_second lo b⟩, ?_, H.precision le lt.le b⟩
  change lower (j + 1) (i + 1) • cofactor p (j + 1) • H.P = cofactor p (i + 1) • H.P
  rw [← mul_smul, cofactor_lower (H.group.dvd (by omega)) (by omega)]

end Ready
end SQIsign.Hints
