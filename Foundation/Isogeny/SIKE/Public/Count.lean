module

public import Foundation.Isogeny.SIKE.Public.Basis
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Abel

/-!
# Exact public starting-curve cardinality

The two independent torsion pairs exhibit a subgroup of order (p+1)².
The elementary bound of two points per abscissa and one point at
infinity excludes every greater multiple of that order.
-/

@[expose] public section

open Isogeny

namespace SIKE.Public

open Isogeny.Modulus

section Coordinates

variable {G : Type} [AddCommGroup G] {n m : Nat}

private theorem reduce {P : G} (h : n • P = 0) (a : Nat) : (a % n) • P = a • P := by
  have e := congrArg (fun i : Nat => i • P) (Nat.mod_add_div a n)
  simpa only [add_smul, Nat.mul_comm n, mul_smul, h, smul_zero, add_zero] using e

/-- Coordinates of the public basis in an additive group. -/
def coordinates [NeZero n] (B : SIDH.Basis G n) : ZMod n × ZMod n →+ G :=
  AddMonoidHom.mk' (fun z => z.1.val • B.p + z.2.val • B.q) (by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add, reduce B.left, reduce B.right, add_smul]
    abel)

theorem coordinates_injective [NeZero n] (B : SIDH.Basis G n) :
    Function.Injective (coordinates B) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ e
  obtain ⟨a, b⟩ := B.independent x.val y.val e
  have aux (x : ZMod n) (h : n ∣ x.val) : x = 0 := by
    have hx := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rwa [ZMod.natCast_zmod_val] at hx
  exact Prod.ext (aux x a) (aux y b)

private theorem split (L : SIDH.Basis G n) (R : SIDH.Basis G m) (cop : n.Coprime m)
    (a b : Nat) (h : a • (L.p + R.p) + b • (L.q + R.q) = 0) :
    n ∣ a ∧ n ∣ b := by
  have e := congrArg (m • ·) h
  simp only [smul_add, smul_comm m a, smul_comm m b, R.left, R.right,
    smul_zero, add_zero, ← mul_smul] at e
  obtain ⟨ha, hb⟩ := L.independent _ _ e
  exact ⟨cop.dvd_of_dvd_mul_right ha, cop.dvd_of_dvd_mul_right hb⟩

/-- Combine the prime-power bases by adding corresponding points. -/
def combine (L : SIDH.Basis G n) (R : SIDH.Basis G m) (cop : n.Coprime m) :
    SIDH.Basis G (n * m) where
  p := L.p + R.p
  q := L.q + R.q
  left := by rw [smul_add, mul_smul, smul_comm, L.left, mul_smul, R.left]; simp
  right := by rw [smul_add, mul_smul, smul_comm, L.right, mul_smul, R.right]; simp
  independent a b h := by
    have l := split L R cop a b h
    rw [add_comm L.p, add_comm L.q] at h
    have r := split R L cop.symm a b h
    exact ⟨cop.mul_dvd_of_dvd_of_dvd l.1 r.1, cop.mul_dvd_of_dvd_of_dvd l.2 r.2⟩

theorem basis_dvd [NeZero n] (B : SIDH.Basis G n) : n ^ 2 ∣ Nat.card G := by
  have h := AddSubgroup.card_dvd_of_injective _ (coordinates_injective B)
  rwa [Nat.card_prod, Nat.card_zmod, ← sq] at h

end Coordinates

variable {F : Type} [Field F] [Fintype F]

private noncomputable def sign (y : F) : Bool :=
  decide (Fintype.equivFin F y ≤ Fintype.equivFin F (-y))

private noncomputable def tag : Points F → Option (F × Bool)
  | .zero => none
  | .some x y _ => some (x, sign y)

private theorem tag_injective : Function.Injective (tag (F := F)) := by
  intro x z h
  cases x with
  | zero => cases z <;> simp_all only [tag, reduceCtorEq]
  | some x y hp =>
    cases z with
    | zero => contradiction
    | some u v hq =>
      rw [tag, tag, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, s⟩ := h
      have eq : y ^ 2 = v ^ 2 := ((equation _ _).mp hp.1).trans ((equation _ _).mp hq.1).symm
      have he : y = v := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
        · exact e
        · subst y
          rw [sign, sign, neg_neg, decide_eq_decide] at s
          exact (Fintype.equivFin F).injective (by omega)
      subst v
      rfl

/-- Bound the affine fibres by two, tracking infinity separately. -/
theorem point_bound (F : Type) [Field F] [Fintype F] :
    Nat.card (Points F) ≤ Fintype.card F * 2 + 1 := by
  have h := Nat.card_le_card_of_injective _ (tag_injective (F := F))
  simpa [Nat.card_eq_fintype_card] using h

variable {p : Nat} [Modulus p]

/-- Cardinality of the starting curve from its full public basis. -/
theorem cardinal {n m : Nat} (eq : n * m = p + 1) (cop : n.Coprime m)
    (L : SIDH.Basis (Points (K p)) n) (R : SIDH.Basis (Points (K p)) m) :
    Nat.card (Points (K p)) = (p + 1) ^ 2 := by
  have : Finite (Points (K p)) := Finite.of_injective _ tag_injective
  have : NeZero (n * m) := ⟨by omega⟩
  have dvd := basis_dvd (combine L R cop)
  rw [eq] at dvd
  apply Nat.eq_of_dvd_of_lt_two_mul Nat.card_pos.ne' dvd
  apply lt_of_le_of_lt (point_bound _)
  rw [Modulus.order]
  rw [show 2 * (p + 1) ^ 2 = p ^ 2 * 2 + 4 * p + 2 by ring]
  omega

/-- Every public-curve point has unique coordinates in the combined basis. -/
theorem spanning {n m : Nat} [NeZero (n * m)] (eq : n * m = p + 1)
    (cop : n.Coprime m) (L : SIDH.Basis (Points (K p)) n) (R : SIDH.Basis (Points (K p)) m) :
    Function.Bijective (coordinates (combine L R cop)) := by
  have : Finite (Points (K p)) := Finite.of_injective _ tag_injective
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨coordinates_injective _, ?_⟩
  rw [Nat.card_prod, Nat.card_zmod, cardinal eq cop L R, eq, sq]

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
  rw [ZMod.val_natCast, ZMod.val_natCast, reduce L.left, reduce L.right]
  obtain ⟨u, eu⟩ := ha
  obtain ⟨v, ev⟩ := hb
  rw [smul_add, smul_add, eu, ev, Nat.mul_comm m u, Nat.mul_comm m v]
  simp only [mul_smul, R.left, R.right, smul_zero, add_zero]

end SIKE.Public
