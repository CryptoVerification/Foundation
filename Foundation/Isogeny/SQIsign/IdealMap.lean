module

public import Foundation.Isogeny.SQIsign.Deuring
public import Foundation.Isogeny.SQIsign.Generate

/-!
# Ideal kernels and the map used by KeyGen

The geometric quotient is surjective over the algebraic closure. It need
not be surjective on the rational points. Equivariance of the two maps
allows descent of the dual to fixed points.
-/

@[expose] public section

namespace SQIsign.Deuring

open Isogeny Isogeny.Modulus Hints

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {n : Nat}

/-- A quotient whose kernel is killed by n has a unique additive dual. -/
theorem dual (φ : G →+ H) (onto : Function.Surjective φ)
    (kill : ∀ P, φ P = 0 → n • P = 0) :
    ∃! ψ : H →+ G, (∀ P, ψ (φ P) = n • P) ∧ ∀ Q, φ (ψ Q) = n • Q := by
  let f (Q : H) := n • (onto Q).choose
  have left (P : G) : f (φ P) = n • P := by
    have h := kill ((onto (φ P)).choose - P) (by rw [map_sub, (onto _).choose_spec, sub_self])
    exact sub_eq_zero.mp (by rwa [smul_sub] at h)
  let ψ := AddMonoidHom.mk' f (by
    intro Q T
    obtain ⟨P, rfl⟩ := onto Q
    obtain ⟨R, rfl⟩ := onto T
    rw [← map_add, left, left, left, smul_add])
  refine ⟨ψ, ⟨left, ?_⟩, ?_⟩
  · intro Q
    obtain ⟨P, rfl⟩ := onto Q
    change φ (f (φ P)) = _
    rw [left, map_nsmul]
  · intro g hg
    ext Q
    obtain ⟨P, rfl⟩ := onto Q
    exact (hg.1 P).trans (left P).symm

/-- Rational points are precisely the fixed points of the given Frobenius. -/
structure Rational (X G : Type) [AddCommGroup X] [AddCommGroup G] where
  /-- Inclusion into the geometric points. -/
  inc : X →+ G
  /-- The inclusion is faithful. -/
  inj : Function.Injective inc
  /-- Base-field Frobenius. -/
  frob : G →+ G
  /-- Characterization of rational points. -/
  fixed : ∀ P, frob P = P ↔ ∃ x, inc x = P

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

private theorem restrict (u : Rational X G) (v : Rational Y H)
    (φ : G →+ H) (eq : ∀ P, v.frob (φ P) = φ (u.frob P)) :
    ∃ f : X →+ Y, ∀ x, v.inc (f x) = φ (u.inc x) := by
  have exists_y (x : X) : ∃ y, v.inc y = φ (u.inc x) :=
    (v.fixed _).mp (by rw [eq, (u.fixed _).mpr ⟨x, rfl⟩])
  choose f hf using exists_y
  refine ⟨AddMonoidHom.mk' f ?_, hf⟩
  intro x y
  apply v.inj
  rw [hf, map_add, map_add, map_add, hf, hf]

/-- Both rational maps and their degree identities follow from the
geometric kernel, surjectivity and the field of definition. -/
theorem rational_maps (u : Rational X G) (v : Rational Y H)
    (φ : G →+ H) (onto : Function.Surjective φ)
    (eq : ∀ P, v.frob (φ P) = φ (u.frob P))
    (kill : ∀ P, φ P = 0 → n • P = 0) :
    ∃ (f : X →+ Y) (g : Y →+ X), (∀ x, v.inc (f x) = φ (u.inc x)) ∧
      (∀ x, g (f x) = n • x) ∧ ∀ y, f (g y) = n • y := by
  obtain ⟨ψ, ⟨left, right⟩, _⟩ := dual φ onto kill
  have comm (Q : H) : u.frob (ψ Q) = ψ (v.frob Q) := by
    obtain ⟨P, rfl⟩ := onto Q
    rw [left, eq, left, map_nsmul]
  obtain ⟨f, hf⟩ := restrict u v φ eq
  obtain ⟨g, hg⟩ := restrict v u ψ comm
  refine ⟨f, g, hf, fun x => u.inj ?_, fun y => v.inj ?_⟩
  · rw [hg, hf, left, map_nsmul]
  · rw [hf, hg, right, map_nsmul]

/-- The map at line 4 of Algorithm 3.22 suffices with no separate
rational dual or basis change supplied by the caller. -/
theorem key {s : Parameters} [Modulus s.p] {k c b : Nat} {T : Base.Data}
    {B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))}
    (cert : Base.Verified s k c T B) (period : Base.Period c b) (small : 2 * c ≤ 2 ^ (k + 1))
    (pos : 0 < s.bits) (A : Field.Curve s.p) (nz : A.val ≠ 0)
    (u : Rational (Points (0 : K s.p)) G) (v : Rational (Points A.val) H)
    (ρ : Quat.order s.p →+* AddMonoid.End G) (I : Ideal (Quat.order s.p))
    (odd : Odd n) (mem : (n : Quat.order s.p) ∈ I)
    (φ : G →+ H) (onto : Function.Surjective φ) (ker : φ.ker = kernel ρ I)
    (eq : ∀ P, v.frob (φ P) = φ (u.frob P))
    (target : ∀ U : Other A.val, (s.p + 1) • U = 0)
    (witness : ∃ w, 0 < w ∧ w < s.p ∧ accepts A.val w = true) :
    ∃ (f : Points (0 : K s.p) →+ Points A.val) (P : SIDH.Basis (Points A.val) (2 ^ (s.bits + 2))),
      (∀ x, v.inc (f x) = φ (u.inc x)) ∧ P.p = f (Base.restrict B cert.parameters.challenge).p ∧
      P.q = f (Base.restrict B cert.parameters.challenge).q ∧ Key.Issued s A P := by
  have kill (P : G) (h : φ P = 0) : n • P = 0 := by
    rw [← AddMonoidHom.mem_ker, ker] at h
    have e := h _ mem
    simpa using e
  obtain ⟨f, g, hf, left, _⟩ := rational_maps u v φ onto eq kill
  exact ⟨f, _, hf, rfl, rfl, Key.of_odd_degree cert period small pos A nz f g odd left
    target witness⟩

end SQIsign.Deuring
