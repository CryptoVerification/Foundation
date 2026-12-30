module

public import Foundation.Isogeny.SIKE.Public.Count
public import Foundation.Isogeny.SIKE.Public.Order434
public import Foundation.Isogeny.SIKE.Public.Order503
public import Foundation.Isogeny.SIKE.Public.Order610
public import Foundation.Isogeny.SIKE.Public.Order751
public import Foundation.Isogeny.SIKE.Public.Shape

/-!
# The four published SIKE starting curves and their exact torsion bases

Functional verification of the historical uncompressed tables in §1.6.
These results do not provide a security guarantee.
-/

@[expose] public section

open Isogeny

namespace SIKE.Public

open Isogeny.Modulus

/-- Orders of the points represented by an uncompressed triple. -/
theorem orders {G : Type} [AddCommGroup G] {n : Nat} [NeZero n] (B : SIDH.Basis G n) :
    addOrderOf B.p = n ∧ addOrderOf B.q = n ∧ addOrderOf (B.p - B.q) = n :=
  ⟨by simpa [SIDH.Basis.point] using B.order 0, B.second, B.diff (NeZero.pos n)⟩

/-- Every point of the indicated torsion subgroup has unique coordinates. -/
def Full {G : Type} [AddCommGroup G] {n : Nat} [NeZero n] (B : SIDH.Basis G n) : Prop :=
  ∀ P : G, n • P = 0 → ∃! x, Torsion.coordinates B x = P

/-- The curve cardinality and both complete bases from the specification. -/
structure Verified (s : Sizes) [Modulus s.modulus]
    (L : SIDH.Basis (Points (K s.modulus)) (2 ^ s.two))
    (R : SIDH.Basis (Points (K s.modulus)) (3 ^ s.three)) : Prop where
  /-- The full group of rational points on E₀ over the quadratic extension. -/
  count : Nat.card (Points (K s.modulus)) = (s.modulus + 1) ^ 2
  /-- Completeness of the two-power pair. -/
  left : Full L
  /-- Completeness of the three-power pair. -/
  right : Full R

theorem verify (s : Sizes) [Modulus s.modulus]
    (L : SIDH.Basis (Points (K s.modulus)) (2 ^ s.two))
    (R : SIDH.Basis (Points (K s.modulus)) (3 ^ s.three)) : Verified s L R := by
  have eq : 2 ^ s.two * 3 ^ s.three = s.modulus + 1 := by
    rw [Sizes.modulus, Nat.sub_add_cancel (show 0 < 2 ^ s.two * 3 ^ s.three by positivity)]
  have cop := (show Nat.Coprime 2 3 by decide).pow s.two s.three
  exact ⟨cardinal eq cop L R, torsion eq cop L R,
    torsion ((Nat.mul_comm _ _).trans eq) cop.symm R L⟩

/-- Exact annihilator of the full rational starting group at every level. -/
theorem Verified.exponent {s : Sizes} [Modulus s.modulus]
    {L : SIDH.Basis (Points (K s.modulus)) (2 ^ s.two)}
    {R : SIDH.Basis (Points (K s.modulus)) (3 ^ s.three)}
    (h : Verified s L R) (r : Nat) :
    (∀ P : Points (K s.modulus), r • P = 0) ↔ s.modulus + 1 ∣ r := by
  have eq : 2 ^ s.two * 3 ^ s.three = s.modulus + 1 := by
    rw [Sizes.modulus, Nat.sub_add_cancel (show 0 < 2 ^ s.two * 3 ^ s.three by positivity)]
  have B := Torsion.combine L R ((show Nat.Coprime 2 3 by decide).pow s.two s.three)
  rw [eq] at B
  exact Torsion.annihilator B h.count r

theorem P434.verified : Verified p434 P434.leftBasis P434.rightBasis :=
  verify p434 P434.leftBasis P434.rightBasis

theorem P503.verified : Verified p503 P503.leftBasis P503.rightBasis :=
  verify p503 P503.leftBasis P503.rightBasis

set_option exponentiation.threshold 512 in
theorem P610.verified : Verified p610 P610.leftBasis P610.rightBasis :=
  verify p610 P610.leftBasis P610.rightBasis

set_option exponentiation.threshold 512 in
theorem P751.verified : Verified p751 P751.leftBasis P751.rightBasis :=
  verify p751 P751.leftBasis P751.rightBasis

set_option maxRecDepth 50000 in
theorem P434.shape : Shape (p434.two - 1) P434.left P434.right := by
  apply SIKE.Public.shape _ _ P434.binary
  all_goals decide +kernel

set_option maxRecDepth 50000 in
theorem P503.shape : Shape (p503.two - 1) P503.left P503.right := by
  apply SIKE.Public.shape _ _ P503.binary
  all_goals decide +kernel

set_option maxRecDepth 50000 in
theorem P610.shape : Shape (p610.two - 1) P610.left P610.right := by
  apply SIKE.Public.shape _ _ P610.binary
  all_goals decide +kernel

set_option maxRecDepth 50000 in
theorem P751.shape : Shape (p751.two - 1) P751.left P751.right := by
  apply SIKE.Public.shape _ _ P751.binary
  all_goals decide +kernel

end SIKE.Public
