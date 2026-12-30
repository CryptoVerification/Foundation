module

public import Foundation.Isogeny.SQIsign.IdealMap
public import Foundation.Isogeny.SQIsign.Sampling

/-!
# The exponent on all rational quotients of the starting curve

The relation j² = -p and the realization of j by p-power Frobenius
give the p²-power Frobenius on the geometric points. Its scalar formula
descends through every surjective equivariant quotient.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny

variable (p : Nat) [Modulus p]

/-- The Frobenius generator j in the integral basis. -/
def j := entry p (0,-1,2,0)

/-- The order-four generator in the integral basis. -/
def i := entry p (0,1,0,0)

theorem j_square : j p * j p = -(p : order p) := by
  apply Subtype.ext
  change embed p (0,-1,2,0) * embed p (0,-1,2,0) = ((-(p : order p)) : B p)
  ext <;> simp [embed]

theorem i_square : i p * i p = -1 := by
  apply Subtype.ext
  change embed p (0,1,0,0) * embed p (0,1,0,0) = ((-(1 : order p)) : B p)
  ext <;> simp [embed]

theorem anticommute : i p * j p = -(j p * i p) := by
  apply Subtype.ext
  change embed p (0,1,0,0) * embed p (0,-1,2,0) =
    -(embed p (0,-1,2,0) * embed p (0,1,0,0))
  ext <;> simp [embed]

end SQIsign.Quat

namespace SQIsign.Deuring

open Isogeny Isogeny.Modulus Hints

variable {p : Nat} [Modulus p] {G H X Y : Type}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup X] [AddCommGroup Y]

/-- Compatibility of Definition 2.2.1 with the field of definition. -/
def Realizes (u : Rational X G) (ρ : Quat.order p →+* AddMonoid.End G) :=
  ∀ P, u.frob P = ρ (Quat.j p) (ρ (Quat.j p) P)

theorem scalar {u : Rational X G} {ρ : Quat.order p →+* AddMonoid.End G}
    (realizes : Realizes u ρ) (P : G) : u.frob P = -(p • P) := by
  rw [realizes]
  change (ρ (Quat.j p) * ρ (Quat.j p)) P = _
  rw [← map_mul, Quat.j_square, map_neg, map_natCast]
  change -((p : AddMonoid.End G) P) = _
  simp

/-- No surjectivity on the finite group of rational points is used. -/
theorem quotient_exponent {u : Rational X G} {ρ : Quat.order p →+* AddMonoid.End G}
    (realizes : Realizes u ρ) (v : Rational Y H) (φ : G →+ H)
    (onto : Function.Surjective φ) (comm : ∀ P, v.frob (φ P) = φ (u.frob P))
    (y : Y) : (p + 1) • y = 0 := by
  have fixed := (v.fixed (v.inc y)).mpr ⟨y,rfl⟩
  obtain ⟨P,hp⟩ := onto (v.inc y)
  rw [← hp, comm, scalar realizes, map_neg, map_nsmul, hp] at fixed
  apply v.inj
  rw [map_nsmul, map_zero, succ_nsmul, ← eq_neg_iff_add_eq_zero]
  exact neg_eq_iff_eq_neg.mp fixed

/-- The geometric key map followed by the quotient at (0,0). -/
theorem marked_exponent {u : Rational X G} {ρ : Quat.order p →+* AddMonoid.End G}
    (realizes : Realizes u ρ) {A : K p} (v : Rational (Points A) H)
    (φ : G →+ H) (onto : Function.Surjective φ)
    (comm : ∀ P, v.frob (φ P) = φ (u.frob P))
    {T : Type} [AddCommGroup T] (w : Rational (Other A) T)
    (π : H →+ T) (surj : Function.Surjective π)
    (equiv : ∀ Q, w.frob (π Q) = π (v.frob Q)) :
    ∀ U : Other A, (p + 1) • U = 0 :=
  quotient_exponent realizes w (π.comp φ) (surj.comp onto)
    (fun P => by simp only [AddMonoidHom.comp_apply, equiv, comm])

end SQIsign.Deuring
