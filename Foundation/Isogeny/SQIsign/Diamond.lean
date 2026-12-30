module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Kani diamond on geometric points

For the square in Figure 3 of the SQIsign specification, C denotes the
challenge, A the commitment, B the auxiliary curve sent in the signature
and T the other factor. The four input arrows commute. We derive the mixed
dual identities and the scalar compositions of the two surface maps.
-/

@[expose] public section

namespace SQIsign.Kani

/-- A separable map with both degree identities on geometric points. -/
structure Edge (X Y : Type) [AddCommGroup X] [AddCommGroup Y] (d : Nat) where
  /-- Forward isogeny. -/
  map : X →+ Y
  /-- Dual isogeny. -/
  dual : Y →+ X
  /-- Surjectivity over the algebraic closure. -/
  onto : Function.Surjective map
  /-- First dual identity. -/
  left : ∀ x, dual (map x) = d • x
  /-- Second dual identity. -/
  right : ∀ y, map (dual y) = d • y

/-- The individual degrees and one commutative square, with no surface identities. -/
structure Diamond (C A B T : Type) [AddCommGroup C] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] (q d : Nat) where
  /-- The response map. -/
  φ : Edge C A q
  /-- Map from the commitment to the auxiliary curve. -/
  ψ : Edge A B d
  /-- Other side with complementary degree. -/
  α : Edge C T d
  /-- Other side of response degree. -/
  β : Edge T B q
  /-- The two routes agree. -/
  commutes : ∀ c, ψ.map (φ.map c) = β.map (α.map c)

namespace Diamond

variable {C A B T : Type} [AddCommGroup C] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] {q d : Nat} (K : Diamond C A B T q d)

theorem cross (a : A) : K.β.dual (K.ψ.map a) = K.α.map (K.φ.dual a) := by
  obtain ⟨c, rfl⟩ := K.φ.onto a
  rw [K.commutes, K.β.left, K.φ.left, map_nsmul]

theorem other (t : T) : K.ψ.dual (K.β.map t) = K.φ.map (K.α.dual t) := by
  obtain ⟨c, rfl⟩ := K.α.onto t
  rw [← K.commutes, K.ψ.left, K.α.left, map_nsmul]

theorem dual (b : B) : K.φ.dual (K.ψ.dual b) = K.α.dual (K.β.dual b) := by
  obtain ⟨a, rfl⟩ := K.ψ.onto b
  rw [K.ψ.left, map_nsmul, K.cross, K.α.left]

/-- Product isogeny used at verification. -/
def verify : C × B →+ A × T where
  toFun z := (K.φ.map z.1 + K.ψ.dual z.2, K.β.dual z.2 - K.α.map z.1)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> abel

/-- Dual product isogeny used at response generation. -/
def sign : A × T →+ C × B where
  toFun z := (K.φ.dual z.1 - K.α.dual z.2, K.ψ.map z.1 + K.β.map z.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> abel

/-- The response points before their simultaneous basis change. -/
def lift : A →+ C × B := K.φ.dual.prod K.ψ.map

theorem lift_eq (a : A) : K.lift a = K.sign (a, 0) := by simp [sign, lift]

theorem verify_sign (z : A × T) : K.verify (K.sign z) = (q + d) • z := by
  rcases z with ⟨a, t⟩
  apply Prod.ext <;> simp [verify, sign, K.φ.right, K.α.right, K.ψ.left, K.β.left,
    K.cross, K.other, add_smul]

theorem sign_verify (z : C × B) : K.sign (K.verify z) = (q + d) • z := by
  rcases z with ⟨c, b⟩
  apply Prod.ext <;> simp [verify, sign, K.φ.left, K.α.left, K.ψ.right, K.β.right,
    K.dual, K.commutes, add_smul] <;> abel

end Diamond
end SQIsign.Kani
