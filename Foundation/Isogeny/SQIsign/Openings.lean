module

public import Foundation.Isogeny.SQIsign.Arithmetic
public import Foundation.Isogeny.SQIsign.IdealMap
public import Foundation.SQIsign.Bounds

/-!
# Checking the geometric certificate in Lemma 8.1.2

A certificate supplied for two accepted openings must represent the
comparison of the two paths. Its non-scalar property and the p⁴ bound
are consequences, not fields of the certificate.
-/

@[expose] public section

namespace SQIsign.Geometry

open Challenge
noncomputable section

private theorem odd_cancel {X : Type} [AddCommGroup X] {y : X} {d l : Nat}
    (odd : Odd d) (a : d • y = 0) (b : (2 ^ l : Nat) • y = 0) : y = 0 := by
  have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr a)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr b)
  rw [((Nat.coprime_two_right.mpr odd).pow_right l).gcd_eq_one] at dvd
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd

/-- Two maps to the same commitment, each factored through a cyclic
challenge and an odd-degree response. Only pointwise laws are needed. -/
structure Path {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {l : Nat}
    (B : SIDH.Basis X (2 ^ (l + 2))) (c : BitVec l) (e : Nat) where
  /-- Odd part of the degree. -/
  d : Nat
  odd : Odd d
  short : d < 2 ^ (e - 1)
  /-- The path and its dual. -/
  f : X →+ Y
  dual : Y →+ X
  right : ∀ y, f (dual y) = (2 ^ l * d : Nat) • y
  /-- The cyclic kernel is killed by the path. -/
  kill : f (generator B c) = 0
  /-- Pulling back through the response recovers a multiple of the quotient map. -/
  quotient : ∀ P, f P = 0 → ∃ z : ℤ, d • P = z • generator B c

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {l e : Nat}
    {B : SIDH.Basis X (2 ^ (l + 2))} {c t : BitVec l}

/-- The public challenge chain followed by any odd response edge
produces the required path, including its kernel and dual laws. -/
theorem Path.of_chain {D : SIDH.Geometry} {x : D.Curve} (backend : D.Backend)
    (basis : SIDH.Basis (D.Point x) (2 ^ (l + 2))) (word : BitVec l)
    {d : Nat} (odd : Odd d) (short : d < 2 ^ (e - 1))
    (response : Kani.Edge (D.Point (chain backend basis word).target) Y d) :
    ∃ F : Path (Y := Y) basis word e, F.d = d ∧
      F.f = response.map.comp (chain backend basis word).push := by
  have spec := Challenge.quotient backend basis word
  obtain ⟨u, ⟨_,hu⟩, _⟩ := Deuring.dual _ spec.onto
    (n := 2 ^ l) (by
      intro P h
      obtain ⟨z,rfl⟩ := (spec.kernel _).mp h
      rw [smul_comm, addOrderOf_dvd_iff_nsmul_eq_zero.mp (order basis word).dvd, smul_zero])
  refine ⟨⟨d, odd, short, response.map.comp (chain backend basis word).push,
    u.comp response.dual, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro y
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hu, map_nsmul,
      response.right, mul_smul]
  · rw [AddMonoidHom.comp_apply, spec.kernel.kill, map_zero]
  · intro P h
    apply (spec.kernel _).mp
    rw [AddMonoidHom.comp_apply] at h
    rw [map_nsmul, ← response.left, h, map_zero]

/-- Divisibility is required on geometric points, not on the finite rational subgroup. -/
theorem Path.distinct (F : Path (Y := Y) B c e) (T : Path (Y := Y) B t e)
    (divide : Function.Surjective fun P : X => (2 ^ l : Nat) • P)
    (ne : c ≠ t) (z : ℤ) (scalar : ∀ P, T.dual (F.f P) = z • P) : False := by
  have hz : ((2 ^ l : Nat) : ℤ) ∣ z := by
    rw [← order B c, addOrderOf_dvd_iff_zsmul_eq_zero, ← scalar, F.kill, map_zero]
  obtain ⟨m, rfl⟩ := hz
  let Q := generator B t
  have killed : (2 ^ l : Nat) • Q = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (order B t).dvd
  obtain ⟨P,hP⟩ := divide Q
  change (2 ^ l : Nat) • P = Q at hP
  have eq := T.right (F.f P)
  rw [scalar, mul_smul, natCast_zsmul, smul_comm, hP, map_zsmul,
      show T.f Q = 0 from T.kill, smul_zero, Nat.mul_comm, mul_smul,
      ← map_nsmul, hP] at eq
  have zero : F.f Q = 0 :=
    odd_cancel T.odd eq.symm (by rw [← map_nsmul, killed, map_zero])
  obtain ⟨r, hr⟩ := F.quotient Q zero
  have cop := (Nat.coprime_two_right.mpr F.odd).pow_right l
  have bez := congrArg (fun a : ℤ => a • Q) (Nat.gcd_eq_gcd_ab F.d (2 ^ l))
  rw [cop.gcd_eq_one, Nat.cast_one, one_smul, add_smul, mul_comm (F.d : ℤ),
    mul_comm ((2 ^ l : Nat) : ℤ), mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
    killed, smul_zero, add_zero, hr, ← mul_smul] at bez
  exact ne (unique B t c _ bez).symm

variable {S : Suite} (G : Geometry S) (R : Arithmetic S)

/-- A geometric interpretation of the certificate returned by the backend. -/
structure Comparison (x : S.Key) (a : S.Curve) (σ τ : S.Signature) (α : G.Map) where
  first : Path (Y := R.Points a) (R.basis x) σ.1 S.params.exponent
  second : Path (Y := R.Points a) (R.basis x) τ.1 S.params.exponent
  source : G.source α = x.1
  target : G.target α = x.1
  efficient : G.efficient α
  degree : G.degree α = (2 ^ S.params.bits * first.d) * (2 ^ S.params.bits * second.d)
  realizes : ∀ z, α = G.scalar x.1 z → ∀ P, second.dual (first.f P) = z • P

private theorem size {s : Parameters} {f b : Nat} (v : s.Valid f b) {d : Nat}
    (h : d < 2 ^ (s.exponent - 1)) : 2 ^ s.bits * d ≤ s.p ^ 2 := by
  have o : 0 < b := by have := v.odd; exact Nat.pos_of_ne_zero (by rintro rfl; simp at this)
  have k : 2 ^ f ≤ s.p + 1 :=
    v.factor ▸ Nat.le_mul_of_pos_left _ o
  have t (u : Nat) (hu : u < f) : 2 ^ u ≤ s.p := by
    have := (Nat.pow_lt_pow_right (show 1 < 2 by decide) hu).trans_le k
    omega
  rw [sq]
  exact Nat.mul_le_mul (t _ (by have := v.challenge; omega))
    (h.le.trans (t _ (by have := v.response; omega)))

variable {G R}

/-- Discharge the non-scalar and degree obligations uniformly for all valid parameters. -/
theorem Comparison.valid {x : S.Key} {a : S.Curve} {σ τ : S.Signature} {α : G.Map}
    (D : G.Comparison R x a σ τ α) {f b : Nat} (v : S.params.Valid f b)
    (divide : Function.Surjective fun P : R.Points x.1 => (2 ^ S.params.bits : Nat) • P)
    (ne : σ.1 ≠ τ.1) : G.OneEnd x α := by
  refine ⟨D.source, D.target, D.efficient, ?_, fun z h =>
    D.first.distinct D.second divide ne z (D.realizes z h)⟩
  rw [D.degree, show S.params.p ^ 4 = S.params.p ^ 2 * S.params.p ^ 2 from pow_add _ 2 2]
  exact Nat.mul_le_mul (size v D.first.short) (size v D.second.short)

/-- The supplied certificate checker must apply to every accepted pair,
including pairs that are never emitted by the honest signer. -/
def checked {f b : Nat} (v : S.params.Valid f b)
    (divide : ∀ x : S.Key, Function.Surjective fun P : R.Points x.1 =>
      (2 ^ S.params.bits : Nat) • P)
    (witness : S.Key → S.Signature → S.Signature → Option G.Map)
    (cert : ∀ x a σ τ, σ.1 ≠ τ.1 → S.recover x σ = some a → S.recover x τ = some a →
      ∃ α, witness x σ τ = some α ∧ Nonempty (G.Comparison R x a σ τ α)) :
    G.TwoOpenings where
  witness := witness
  valid := by
    intro x a σ τ ne h h'
    obtain ⟨α, ok, ⟨D⟩⟩ := cert x a σ τ ne h h'
    exact ⟨α, ok, D.valid v (divide x) ne⟩

end
end SQIsign.Geometry
