module

public import Foundation.Isogeny.SQIsign.Halving
public import Foundation.Isogeny.SQIsign.Factors
import Mathlib.Tactic.Linarith

/-!
# Faithfulness on geometric points

The Frobenius characteristic polynomial may have unspecified trace.
Anticommutation with the order-four automorphism removes that term.
-/

@[expose] public section

namespace SQIsign.Start

open Isogeny Quat WeierstrassCurve.Affine

variable {F : Type} [Field F] [DecidableEq F] [IsAlgClosed F]
    {p : Nat} [Modulus p] [CharP F p]

private theorem vanish {R : Type} [Ring R] {n : Nat} (I J : R)
    (twice : ∀ L : R, L + L = 0 → L = 0)
    (ii : I*I = -1) (anti : I*J = -(J*I)) (t : ℤ) (poly : J*J + n = t • J) :
    J*J = -(n : R) := by
  have comm : I * (J*J + n) = (J*J + n) * I := by
    rw [mul_add, add_mul, Nat.cast_comm, ← mul_assoc I J, anti, neg_mul,
      mul_assoc J I J, anti, mul_neg, neg_neg, mul_assoc]
  have neg : I * (J*J + n) = -((J*J + n) * I) := by
    rw [poly, mul_smul_comm, smul_mul_assoc, anti, smul_neg]
  have zero := twice ((J*J+n)*I) (eq_neg_iff_add_eq_zero.mp (comm.symm.trans neg))
  have h := congrArg (fun f => f * I) zero
  rw [mul_assoc, ii, mul_neg, mul_one, zero_mul, neg_eq_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem faithful (ρ : order p →+* AddMonoid.End (Points F)) : Function.Injective ρ := by
  have oddF := odd (F := F) p
  have torsion : ∃ P : Points F, P ≠ 0 ∧ (2 : Nat) • P = 0 := by
    have := elliptic oddF
    have h : (curve F).Nonsingular 0 0 := equation_iff_nonsingular.mp
      (equation.mpr (by simp))
    exact ⟨_,Point.some_ne_zero h, by
      rw [two_smul]; apply Point.add_self_of_Y_eq; simp [negY, curve]⟩
  intro a b eq
  let x := a-b
  have h : ρ x = 0 := by rw [show x = a-b from rfl, map_sub, eq, sub_self]
  obtain ⟨k,_,hk,_⟩ := integral p x
  have nonneg : 0 ≤ k := by
    have hn : 0 ≤ Quat.norm p x.val := by unfold Quat.norm; positivity
    rw [hk] at hn
    exact_mod_cast hn
  have he : Quat.norm p x.val = (k.toNat : ℚ) := by rw [hk]; exact_mod_cast (Int.toNat_of_nonneg nonneg).symm
  have e := congrArg ρ (scalar_norm x k.toNat he).1
  rw [map_mul, h, mul_zero, map_natCast] at e
  have iz := Arithmetic.scalar_one (divisible oddF) torsion (k.toNat+1) (by
    intro P
    rw [succ_nsmul, ← AddMonoid.End.natCast_apply, ← e]
    exact zero_add _)
  have zero : Quat.norm p x.val = 0 := by rw [he, show k.toNat = 0 by omega]; simp
  rw [Quat.norm, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr (Modulus.prime (p := p)).ne_zero),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at zero
  simp only [sq_eq_zero_iff] at zero
  apply sub_eq_zero.mp
  apply Subtype.ext
  change x.val = 0
  ext
  · exact zero.1.1
  · exact zero.1.2
  · exact zero.2.1
  · exact zero.2.2

/-- Injective action on the actual curve, conditional on the existence of
the usual quadratic Frobenius equation with constant coefficient p. -/
theorem embedding (t : ℤ)
    (poly : (pi (F := F) p).hom * (pi p).hom + (p : AddMonoid.End (Points F)) = t • (pi (F := F) p).hom) :
    ∃ (u : F) (hu : u^2 = -1) (ρ : order p →+* AddMonoid.End (Points F)),
      ρ (i p) = (rotation p hu).hom ∧ ρ (j p) = (pi p).hom ∧ Function.Injective ρ := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (by decide : 0 < 2)
  have twice (L : AddMonoid.End (Points F)) (e : L + L = 0) : L = 0 := by
    ext P
    obtain ⟨Q,rfl⟩ := divisible (odd p) P
    simp only [two_smul, map_add]
    exact DFunLike.congr_fun e Q
  have scalar := vanish _ _ twice (square p hu) (anticommute p hu) t poly
  obtain ⟨ρ,hi,hj⟩ := action hu (divisible (odd p)) scalar
  exact ⟨u,hu,ρ,hi,hj,faithful ρ⟩

end SQIsign.Start
