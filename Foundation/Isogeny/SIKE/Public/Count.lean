module

public import Foundation.Isogeny.SIKE.Public.Basis
public import Foundation.Isogeny.Torsion.Product

/-!
# Exact public starting-curve cardinality

The two independent torsion pairs exhibit a subgroup of order (p+1)².
The elementary bound of two points per abscissa and one point at
infinity excludes every greater multiple of that order.
-/

@[expose] public section

open Isogeny

namespace SIKE.Public

open Isogeny.Modulus Isogeny.Torsion

variable {p : Nat} [Modulus p]

/-- Cardinality of the starting curve from its full public basis. -/
theorem cardinal {n m : Nat} (eq : n * m = p + 1) (cop : n.Coprime m)
    (L : SIDH.Basis (Points (K p)) n) (R : SIDH.Basis (Points (K p)) m) :
    Nat.card (Points (K p)) = (p + 1) ^ 2 := by
  have B := combine L R cop
  rw [eq] at B
  exact card_of_basis (curve (K p)) rfl rfl B (by rw [Modulus.order]; nlinarith [Nat.zero_le p])

/-- Every public-curve point has unique coordinates in the combined basis. -/
theorem spanning {n m : Nat} [NeZero (n * m)] (eq : n * m = p + 1)
    (cop : n.Coprime m) (L : SIDH.Basis (Points (K p)) n) (R : SIDH.Basis (Points (K p)) m) :
    Function.Bijective (coordinates (combine L R cop)) := by
  exact (Torsion.square (combine L R cop) (by rw [cardinal eq cop L R, eq])).bijective

/-- The published pair spans its entire rational torsion subgroup. -/
theorem torsion {n m : Nat} [NeZero n] [NeZero m] (eq : n * m = p + 1)
    (cop : n.Coprime m) (L : SIDH.Basis (Points (K p)) n) (R : SIDH.Basis (Points (K p)) m)
    (P : Points (K p)) (h : n • P = 0) : ∃! x, coordinates L x = P := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (spanning eq cop L R).surjective P
  change n • (a.val • (L.p + R.p) + b.val • (L.q + R.q)) = 0 at h
  simp only [smul_add, smul_comm n a.val, smul_comm n b.val, L.left, L.right,
    smul_zero, zero_add, ← mul_smul] at h
  obtain ⟨ra, rb⟩ := R.independent _ _ h
  have ha := cop.symm.dvd_of_dvd_mul_right ra
  have hb := cop.symm.dvd_of_dvd_mul_right rb
  refine existsUnique_of_exists_of_unique ?_ (fun _ _ hx hy =>
    coordinates_injective L (hx.trans hy.symm))
  refine ⟨(a.val, b.val), ?_⟩
  change (a.val : ZMod n).val • L.p + (b.val : ZMod n).val • L.q =
    a.val • (L.p + R.p) + b.val • (L.q + R.q)
  rw [ZMod.val_natCast, ZMod.val_natCast, reduce_scalar L.left, reduce_scalar L.right]
  obtain ⟨u, eu⟩ := ha
  obtain ⟨v, ev⟩ := hb
  rw [smul_add, smul_add, eu, ev, Nat.mul_comm m u, Nat.mul_comm m v]
  simp only [mul_smul, R.left, R.right, smul_zero, add_zero]

end SIKE.Public
