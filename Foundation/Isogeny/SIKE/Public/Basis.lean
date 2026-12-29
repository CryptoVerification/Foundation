module

public import Foundation.Isogeny.SIKE.Public.Projective

/-!
# Independence via the last nonzero torsion layer

In the two small prime characteristics of the torsion groups, distinct
nonzero points modulo sign are linearly independent. The argument lifts
one prime-power layer at a time.
-/

@[expose] public section

namespace SIKE.Public

section Group

variable {G : Type} [AddCommGroup G] {P Q : G} {l : Nat}

private theorem reduced (h : l • P = 0) (a : Nat) : (a % l) • P = a • P := by
  have e := congrArg (fun i : Nat => i • P) (Nat.mod_add_div a l)
  simpa only [add_smul, Nat.mul_comm l, mul_smul, h, smul_zero, add_zero] using e

private theorem small (hl : l = 2 ∨ l = 3) (hP : l • P = 0) (hQ : l • Q = 0)
    (p : P ≠ 0) (q : Q ≠ 0) (ne : P ≠ Q) (opp : P ≠ -Q) {a b : Nat}
    (sum : a • P + b • Q = 0) : l ∣ a ∧ l ∣ b := by
  rw [← reduced hP, ← reduced hQ] at sum
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  rcases hl with rfl | rfl
  · rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
      rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
        simp [ha, hb, p, q, add_eq_zero_iff_eq_neg, opp] at sum ⊢
  · have p2 : 2 • P = -P := eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact hP)
    have q2 : 2 • Q = -Q := eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact hQ)
    rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with ha | ha | ha <;>
      rcases (show b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 by omega) with hb | hb | hb <;>
        simp [ha, hb, p, q, p2, q2, add_eq_zero_iff_eq_neg, neg_eq_iff_eq_neg, ne, opp] at sum ⊢

/-- Nonzero and distinct modulo sign at the top layer suffice. -/
theorem independent (hl : l = 2 ∨ l = 3) (k : Nat)
    (hP : l ^ (k + 1) • P = 0) (hQ : l ^ (k + 1) • Q = 0)
    (p : l ^ k • P ≠ 0) (q : l ^ k • Q ≠ 0)
    (ne : l ^ k • P ≠ l ^ k • Q) (opp : l ^ k • P ≠ -(l ^ k • Q)) :
    ∀ a b : Nat, a • P + b • Q = 0 → l ^ (k + 1) ∣ a ∧ l ^ (k + 1) ∣ b := by
  induction k generalizing P Q with
  | zero =>
    simp only [Nat.zero_add, pow_zero, pow_one, one_smul] at *
    exact fun _ _ h => small hl hP hQ p q ne opp h
  | succ k ih =>
    intro a b h
    have hp : l • l ^ (k + 1) • P = 0 := by rw [← mul_smul, ← pow_succ', hP]
    have hq : l • l ^ (k + 1) • Q = 0 := by rw [← mul_smul, ← pow_succ', hQ]
    have h' : a • l ^ (k + 1) • P + b • l ^ (k + 1) • Q = 0 := by
      rw [smul_comm a, smul_comm b, ← smul_add, h, smul_zero]
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := small hl hp hq p q ne opp h'
    have e : u • l • P + v • l • Q = 0 := by
      rwa [← mul_smul, ← mul_smul, Nat.mul_comm u, Nat.mul_comm v]
    have r := ih (P := l • P) (Q := l • Q)
      (by rw [← mul_smul, ← pow_succ, hP]) (by rw [← mul_smul, ← pow_succ, hQ])
      (by rwa [← mul_smul, ← pow_succ]) (by rwa [← mul_smul, ← pow_succ])
      (by rwa [← mul_smul, ← mul_smul, ← pow_succ])
      (by rwa [← mul_smul, ← mul_smul, ← pow_succ]) u v e
    rw [pow_succ' l (k + 1)]
    exact ⟨Nat.mul_dvd_mul_left l r.1, Nat.mul_dvd_mul_left l r.2⟩

end Group

variable {F : Type} [Field F] {P Q : Points F} {a b : F × F}

theorem Rep.finite (h : Rep P a) (hz : a.2 ≠ 0) : P ≠ 0 := by
  rintro rfl
  exact hz h

theorem Rep.infinity (h : Rep P a) (hx : a.1 ≠ 0) (hz : a.2 = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y hp =>
    rw [Rep, hz, mul_zero] at h
    exact False.elim (hx h)

theorem Rep.distinct (h : Rep P a) (k : Rep Q b) (hp : a.2 ≠ 0) (hq : b.2 ≠ 0)
    (ne : a.1 * b.2 ≠ b.1 * a.2) : P ≠ Q ∧ P ≠ -Q := by
  cases P with
  | zero => exact False.elim (hp h)
  | some x y h1 =>
    cases Q with
    | zero => exact False.elim (hq k)
    | some x' y' h2 =>
      rw [Rep] at h k
      apply not_or.mp
      rw [← WeierstrassCurve.Affine.Point.X_eq_iff]
      rintro rfl
      apply ne
      rw [h, k]
      ring

end SIKE.Public
