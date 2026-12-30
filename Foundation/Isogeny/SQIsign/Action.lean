module

public import Foundation.Isogeny.SQIsign.Inverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Extending the two generators of Definition 2.2.1 to the full order

Halving i+j is descent along doubling on geometric points. No choice of
a compatible half at each point is required of the caller.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny

variable {p : Nat} [modulus : Modulus p] {G : Type} [AddCommGroup G]

private theorem half (divide : Function.Surjective fun P : G => (2 : Nat) • P)
    (f : AddMonoid.End G) (kill : ∀ P, (2 : Nat) • P = 0 → f P = 0) :
    ∃ u : AddMonoid.End G, u + u = f := by
  let u (P : G) := f (divide P).choose
  have spec (P : G) : u (P+P) = f P := by
    have e := kill ((divide (P+P)).choose - P) (by
      rw [smul_sub, show (2 : Nat) • (divide (P+P)).choose = P+P from (divide _).choose_spec,
        two_smul, sub_self])
    rw [map_sub] at e
    exact sub_eq_zero.mp e
  have add (P Q : G) : u (P+Q) = u P + u Q := by
    obtain ⟨X,rfl⟩ := divide P
    obtain ⟨Y,rfl⟩ := divide Q
    simp only [two_smul, show X + X + (Y + Y) = X + Y + (X + Y) by abel, spec, map_add]
  refine ⟨AddMonoidHom.mk' u add, ?_⟩
  ext P
  exact (add P P).symm.trans (spec P)

private theorem twice_inj (divide : Function.Surjective fun P : G => (2 : Nat) • P)
    {f g : AddMonoid.End G} (eq : f + f = g + g) : f = g := by
  ext P
  obtain ⟨Q,rfl⟩ := divide P
  simp only [two_smul, map_add]
  exact DFunLike.congr_fun eq Q

section Table

variable {R : Type} [Ring R] {I U : R} {t : ℤ}

private def eval (I U : R) (a : Coeff) : R :=
  a.1 • (1 : R) + a.2.1 • I + a.2.2.1 • U + a.2.2.2 • (1 + I*U)

omit modulus in
private theorem multiply (ii : I*I = -1) (ui : U*I = -(1+I*U)) (uu : U*U = -t)
    (ht : t = ((p+1)/4 : Nat)) (v w : Coeff) :
    eval I U (product p v w) = eval I U v * eval I U w := by
  let V := 1 + I*U
  have iv : I*V = I-U := by
    rw [show V = 1 + I*U from rfl, mul_add, ← mul_assoc, ii]
    noncomm_ring
  have vi : V*I = U := by
    change (1 + I*U)*I = _
    rw [add_mul, mul_assoc, ui, show 1 + I*U = V from rfl, mul_neg, iv]
    noncomm_ring
  have uv : U*V = t • I := by
    change U*(1 + I*U) = _
    rw [mul_add, ← mul_assoc, ui, neg_mul, add_mul, mul_assoc, uu, mul_neg,
      zsmul_eq_mul, Int.cast_comm]
    noncomm_ring
  have vu : V*U = U - t • I := by
    change (1 + I*U)*U = _
    rw [add_mul, mul_assoc, uu, mul_neg, zsmul_eq_mul, Int.cast_comm]
    noncomm_ring
  have vv : V*V = V - t • (1 : R) := by
    conv => lhs; arg 2; unfold V
    rw [mul_add, ← mul_assoc, vi, uu, zsmul_eq_mul]
    noncomm_ring
  have iu : I*U = V - 1 := by unfold V; noncomm_ring
  have ui' : U*I = -V := ui
  have uu' : U*U = -(t • (1 : R)) := by rw [uu, zsmul_eq_mul, mul_one]
  rcases v with ⟨a,b,c,d⟩
  rcases w with ⟨e,f,g,h⟩
  simp only [eval, product, ← ht, show 1 + I*U = V from rfl]
  simp only [add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, mul_one, one_mul, ii, iu, ui', uu', iv, vi, vu, uv, vv]
  module

end Table

/-- A quaternionic pair on geometric points determines the half-integral
generators of O₀ as soon as i+j kills the full two-torsion. -/
theorem extend (I J : AddMonoid.End G)
    (divide : Function.Surjective fun P : G => (2 : Nat) • P)
    (ii : I*I = -1) (jj : J*J = -(p : AddMonoid.End G)) (anti : I*J = -(J*I))
    (torsion : ∀ P, (2 : Nat) • P = 0 → I P + J P = 0) :
    ∃ ρ : order p →+* AddMonoid.End G, ρ (i p) = I ∧ ρ (j p) = J := by
  obtain ⟨U,hU⟩ := half divide (I+J) torsion
  have ui : U*I = -(1+I*U) := by
    apply twice_inj divide
    rw [← add_mul, hU, add_mul, ii, ← neg_add, add_add_add_comm, ← mul_add, hU, mul_add, ii,
      anti]
    abel
  let t : ℤ := ((p+1)/4 : Nat)
  have uu : U*U = -(t : AddMonoid.End G) := by
    apply twice_inj divide
    apply twice_inj divide
    have q : p+1 = 4 * ((p+1)/4) := by have := modulus.residue; omega
    have e : (p : AddMonoid.End G)+1 = 4 * t := by
      unfold t
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast]
        using congrArg (fun n : Nat => (n : AddMonoid.End G)) q
    rw [← mul_add, ← add_mul, hU, add_mul, mul_add, mul_add, ii, jj, anti]
    have q' := congrArg Neg.neg e
    calc
      _ = -((p : AddMonoid.End G)+1) := by abel
      _ = _ := by rw [q']; noncomm_ring
  let act := fun a : order p => eval I U ((coordinates p).symm a)
  have value (v : Coeff) : act (entry p v) = eval I U v :=
    congrArg (eval I U) ((coordinates p).symm_apply_apply v)
  have e0 : act 0 = 0 := by simp [act, eval]
  have e1 : act 1 = 1 := by
    rw [← Nat.cast_one (R := order p), entry_nat, value]
    simp [eval]
  have ea (a b : order p) : act (a+b) = act a + act b := by
    simp only [act, map_add, eval, Prod.fst_add, Prod.snd_add, add_smul]
    abel
  have em (a b : order p) : act (a*b) = act a * act b := by
    obtain ⟨v,rfl⟩ := entry_onto p a
    obtain ⟨w,rfl⟩ := entry_onto p b
    rw [entry_mul, value, value, value]
    exact multiply ii ui uu rfl _ _
  let ρ : order p →+* AddMonoid.End G :=
    { toFun := act, map_zero' := e0, map_one' := e1, map_add' := ea, map_mul' := em }
  refine ⟨ρ, ?_, ?_⟩
  · change act (entry p _) = _
    rw [value]
    simp [eval]
  · change act (entry p _) = _
    rw [value]
    simp [eval, two_smul, hU]

end SQIsign.Quat
