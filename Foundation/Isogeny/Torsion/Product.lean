module

public import Foundation.Isogeny.Torsion.Count

/-!
# Rational groups with two coprime torsion bases

A basis with the full cardinality gives a group isomorphism, including
the odd part. The transport result only uses a left dual identity.
-/

@[expose] public section

namespace Isogeny.Torsion

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {m n d : Nat}

private theorem project (B : SIDH.Basis G m) (C : SIDH.Basis G n)
    (co : m.Coprime n) {a b : Nat} (e : a • B.p + b • B.q + (a • C.p + b • C.q) = 0) :
    m ∣ a ∧ m ∣ b := by
  have h := congrArg (fun z : G => n • z) e
  simp only [smul_add, smul_comm n a, smul_comm n b, C.left, C.right, smul_zero,
    add_zero, ← mul_smul] at h
  have k := B.independent _ _ h
  exact ⟨co.dvd_of_dvd_mul_right k.1, co.dvd_of_dvd_mul_right k.2⟩

/-- Add generators in the two coprime primary parts. -/
def combine (B : SIDH.Basis G m) (C : SIDH.Basis G n) (co : m.Coprime n) :
    SIDH.Basis G (m * n) where
  p := B.p + C.p
  q := B.q + C.q
  left := by rw [smul_add, mul_smul, smul_comm m, B.left, mul_smul, C.left]; simp
  right := by rw [smul_add, mul_smul, smul_comm m, B.right, mul_smul, C.right]; simp
  independent := by
    intro a b e
    rw [smul_add, smul_add, add_add_add_comm] at e
    have h := project B C co e
    have k := project (a := a) (b := b) C B co.symm (by rw [add_comm]; exact e)
    exact ⟨co.mul_dvd_of_dvd_of_dvd h.1 k.1, co.mul_dvd_of_dvd_of_dvd h.2 k.2⟩

/-- A dual composition prime to n preserves the full independent pair. -/
def push (B : SIDH.Basis G n) (φ : G →+ H) (ψ : H →+ G)
    (co : n.Coprime d) (dual : ∀ P, ψ (φ P) = d • P) : SIDH.Basis H n where
  p := φ B.p
  q := φ B.q
  left := by rw [← map_nsmul, B.left, map_zero]
  right := by rw [← map_nsmul, B.right, map_zero]
  independent := by
    intro a b h
    have e := congrArg ψ h
    rw [map_add, map_nsmul, map_nsmul, map_zero, dual, dual, ← mul_smul, ← mul_smul] at e
    have v := B.independent _ _ e
    exact ⟨co.dvd_of_dvd_mul_right v.1, co.dvd_of_dvd_mul_right v.2⟩

variable [NeZero n]

/-- Full coordinates, including the group law. -/
noncomputable def square (B : SIDH.Basis G n) (card : Nat.card G = n ^ 2) :
    ZMod n × ZMod n ≃+ G := by
  have := Nat.finite_of_card_ne_zero (α := G) (by rw [card]; exact pow_ne_zero _ (NeZero.ne n))
  exact AddEquiv.ofBijective (coordinates B) ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨coordinates_injective B, by rw [Nat.card_prod, Nat.card_zmod, card, sq]⟩)

/-- A scalar kills the whole group precisely when divisible by the basis order. -/
theorem annihilator (B : SIDH.Basis G n) (card : Nat.card G = n ^ 2) (r : Nat) :
    (∀ P : G, r • P = 0) ↔ n ∣ r := by
  constructor
  · intro h
    rw [← B.order 0, addOrderOf_dvd_iff_nsmul_eq_zero]
    exact h _
  · rintro ⟨k, rfl⟩ P
    obtain ⟨z, rfl⟩ := (square B card).surjective P
    rw [Nat.mul_comm, mul_smul]
    change k • (n • coordinates B z) = 0
    rw [show n • coordinates B z = 0 from (combination B z).property, smul_zero]

end Isogeny.Torsion
