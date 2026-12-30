module

public import Foundation.Isogeny.SQIsign.Hints.Basis
public import Foundation.Isogeny.SQIsign.Hints.Ladder

/-!
# The final permutation in Algorithms 4.94 and 4.95

The projective difference can stand for either sign of the second
point. In both cases it becomes a valid second generator, and the
old second point is now the difference up to sign.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus

section Group

variable {G : Type} [AddCommGroup G] {n : Nat}

/-- The two possible lifts of the selected difference. -/
def branch (P Q : G) (b : Bool) : G := if b then P + Q else P - Q

theorem branch_lower (P Q : G) (m : Nat) (b : Bool) :
    m • branch P Q b = branch (m • P) (m • Q) b := by
  cases b <;> simp [branch, nsmul_sub]

theorem branch_kill (B : SIDH.Basis G n) (b : Bool) : n • branch B.p B.q b = 0 := by
  rw [branch_lower, B.left, B.right]
  cases b <;> simp [branch]

private theorem negative (B : SIDH.Basis G n) (hn : 0 < n) :
    (n - 1) • B.q = -B.q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← succ_nsmul, Nat.sub_add_cancel hn, B.right]

theorem branch_independent (B : SIDH.Basis G n) (hn : 0 < n) (b : Bool)
    (a d : Nat) (e : a • B.p + d • branch B.p B.q b = 0) : n ∣ a ∧ n ∣ d := by
  cases b
  · change a • B.p + d • (B.p - B.q) = 0 at e
    rw [sub_eq_add_neg, ← negative B hn, nsmul_add, ← add_assoc, ← add_nsmul, ← mul_smul] at e
    obtain ⟨h, k⟩ := B.independent _ _ e
    have dvd : n ∣ d := by
      have w : n ∣ d * (n - 1) + d := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
        simp
      exact (Nat.dvd_add_iff_right k).mpr w
    exact ⟨(Nat.dvd_add_iff_left dvd).mpr h, dvd⟩
  · change a • B.p + d • (B.p + B.q) = 0 at e
    rw [nsmul_add, ← add_assoc, ← add_nsmul] at e
    obtain ⟨h, k⟩ := B.independent _ _ e
    exact ⟨(Nat.dvd_add_iff_left k).mpr h, k⟩

/-- New basis after exchanging the last two abscissas. -/
def rotate (B : SIDH.Basis G n) (hn : 0 < n) (b : Bool) : SIDH.Basis G n :=
  ⟨B.p, branch B.p B.q b, B.left, branch_kill B b, branch_independent B hn b⟩

theorem branch_order (B : SIDH.Basis G n) (hn : 0 < n) (b : Bool) :
    addOrderOf (branch B.p B.q b) = n :=
  (rotate B hn b).second

theorem first_order (B : SIDH.Basis G n) : addOrderOf B.p = n := by
  simpa [SIDH.Basis.point] using B.order 0

theorem order_nonzero {P : G} (h : 1 < addOrderOf P) : P ≠ 0 := by
  rintro rfl
  simp at h

end Group

variable {p : Nat} [Modulus p] {A : K p} {n : Nat}

theorem X_nonzero {P : Points A} (reg : A ^ 2 ≠ 4) (large : 2 < addOrderOf P) : X P ≠ 0 := by
  intro eq
  have fin := order_nonzero (show 1 < addOrderOf P by omega)
  have e := x_zero reg fin eq
  rw [e] at large
  exact (not_le.mpr large) (Nat.le_of_dvd (by decide : 0 < 2)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (marked_order reg)))

theorem distinct (B : SIDH.Basis (Points A) n) (hn : 1 < n) : X B.p ≠ X B.q := by
  have hp := order_nonzero (P := B.p) (by rwa [first_order])
  have hq := order_nonzero (P := B.q) (by rwa [B.second])
  intro eq
  rcases (x_equal hp hq).mp eq with e | e
  · have h := branch_order B (by omega) false
    simp [branch, e] at h
    omega
  · have h := branch_order B (by omega) true
    simp [branch, e] at h
    omega

theorem branch_diff (P Q : Points A) (b : Bool) : X (P - branch P Q b) = X Q := by
  cases b <;> simp [branch]

theorem branch_roots (B : SIDH.Basis (Points A) n) (hn : 1 < n) (b : Bool) :
    PairRoots A (X B.p) (X B.q) (X (branch B.p B.q b)) (X (branch B.p B.q (!b))) := by
  have r := pair_roots (P := B.p) (Q := B.q)
    (order_nonzero (by rwa [first_order])) (order_nonzero (by rwa [B.second])) (distinct B hn)
  cases b
  · exact r
  · change PairRoots A _ _ (X (B.p + B.q)) (X (B.p - B.q))
    exact ⟨by rw [add_comm]; exact r.sum, by rw [mul_comm (X (B.p + B.q))]; exact r.prod⟩

/-- The wire-independent triple in Definition 4.4.1. -/
structure Triple (p : Nat) where
  /-- First abscissa. -/
  r : XZ p
  /-- Second abscissa. -/
  s : XZ p
  /-- Difference abscissa. -/
  d : XZ p

/-- Every coordinate is finite, with the prescribed affine value. -/
def Encodes (T : Triple p) (B : SIDH.Basis (Points A) n) : Prop :=
  Represents T.r (X B.p) ∧ Represents T.s (X B.q) ∧ Represents T.d (X (B.p - B.q))

theorem permute {R S D : XZ p} {B : SIDH.Basis (Points A) n} {b : Bool}
    (r : Represents R (X B.p)) (s : Represents S (X B.q))
    (d : Represents D (X (branch B.p B.q b))) (hn : 0 < n) :
    Encodes ⟨R, D, S⟩ (rotate B hn b) :=
  ⟨r, d, by change Represents S (X (B.p - branch B.p B.q b)); rwa [branch_diff]⟩

namespace Ready

variable {k c h j : Nat} (H : Ready A k c h)

/-- Both possible bases after the last permutation. -/
def result (H : Ready A k c h) (le : j ≤ k) (b : Bool) :=
  rotate (H.basis le) (by positivity) b

include H

theorem marked_second (le : j ≤ k) (b : Bool) :
    (2 ^ j : Nat) • (H.result le b).q = marked H.group.regular := by
  cases b
  · exact H.nonzero_diff le
  · exact H.nonzero_sum le

theorem complete (le : j ≤ k) (b : Bool) (P : Points A)
    (hp : (2 ^ (j + 1) : Nat) • P = 0) :
    ∃! z, Torsion.coordinates (H.result le b) z = P :=
  Torsion.full A (odd p) _ _ hp

end Ready
end SQIsign.Hints
