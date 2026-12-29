module

public import Foundation.Isogeny.SIKE.Public.Projective
public import Foundation.Isogeny.Torsion.Independent

/-!
# Independence via the last nonzero torsion layer

In the two small prime characteristics of the torsion groups, distinct
nonzero points modulo sign are linearly independent. The argument lifts
one prime-power layer at a time.
-/

@[expose] public section

namespace SIKE.Public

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
