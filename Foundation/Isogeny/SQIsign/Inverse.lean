module

public import Foundation.Isogeny.SQIsign.Frobenius
public import Foundation.Isogeny.SQIsign.IdealNorm
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The inverse kernel correspondence on inert ideals

An action of O₀ and a single point of order N suffice. The scalar
relations below isolate the last two integral coordinates without
assuming faithfulness on the entire torsion module.
-/

@[expose] public section

namespace SQIsign.Deuring

open Isogeny Quat

variable {p n : Nat} [Modulus p] {G : Type} [AddCommGroup G]
    (ρ : order p →+* AddMonoid.End G)

private def part (a : order p) := a + i p * a * i p

private theorem first (a b c d : ℤ) :
    let u := part (entry p (a,b,c,d))
    u * j p + j p * u = ((-2 * p * c : ℤ) : order p) := by
  apply Subtype.ext
  rw [Subring.coe_intCast]
  ext <;> simp [part, i, j, entry, embed, show (2 : B p) = ⟨2,0,0,0⟩ from rfl]
  ring

private theorem second (a b c d : ℤ) :
    let u := part (entry p (a,b,c,d))
    u * (i p * j p) + (i p * j p) * u = ((-2 * p * d : ℤ) : order p) := by
  apply Subtype.ext
  rw [Subring.coe_intCast]
  ext <;> simp [part, i, j, entry, embed, show (2 : B p) = ⟨2,0,0,0⟩ from rfl]
  ring

private theorem scalar_dvd {P : G} (hp : addOrderOf P = n) (cop : n.Coprime (2*p))
    {a : order p} (dead : ∀ Q, n • Q = 0 → ρ a Q = 0)
    (v : order p) (t : ℤ)
    (eq : part a * v + v * part a = ((-2 * p * t : ℤ) : order p)) : (n : ℤ) ∣ t := by
  have killed : n • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hp.dvd
  have h (Q : G) (hQ : n • Q = 0) : ρ (part a) Q = 0 := by
    rw [part, map_add, map_mul, map_mul]
    change ρ a Q + ρ (i p) (ρ a (ρ (i p) Q)) = 0
    rw [dead Q hQ, dead _ (by rw [← map_nsmul, hQ, map_zero]), map_zero, zero_add]
  have z : (-2 * (p : ℤ) * t) • P = 0 := by
    have e := DFunLike.congr_fun (congrArg ρ eq) P
    rw [map_add, map_mul, map_mul, map_intCast] at e
    change ρ (part a) (ρ v P) + ρ v (ρ (part a) P) = _ at e
    rw [h _ (by rw [← map_nsmul, killed, map_zero]), h _ killed, map_zero, zero_add] at e
    simpa only [AddMonoid.End.intCast_apply] using e.symm
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hp, neg_mul, neg_mul, dvd_neg] at z
  have hc : IsCoprime (n : ℤ) ((2*p : Nat) : ℤ) := cop.isCoprime
  push_cast at hc
  exact hc.dvd_of_dvd_mul_left z

/-- The action on n-torsion is faithful modulo n. Multiplication by the
third basis element moves the first two coordinates into the last two. -/
theorem torsion_exact {P : G} (hp : addOrderOf P = n) (cop : n.Coprime (2*p))
    (z : order p) : (∀ Q, n • Q = 0 → ρ z Q = 0) ↔ ∃ w, z = n • w := by
  constructor
  · obtain ⟨⟨a,b,c,d⟩,rfl⟩ := entry_onto p z
    intro dead
    have hc := scalar_dvd ρ hp cop dead (j p) c (first _ _ _ _)
    have hd := scalar_dvd ρ hp cop dead (i p * j p) d (second _ _ _ _)
    let v := product p (a,b,c,d) (0,0,1,0)
    have aux (Q : G) (hz : n • Q = 0) : ρ (entry p v) Q = 0 := by
      unfold v
      rw [← entry_mul, map_mul]
      apply dead
      change n • ((ρ (entry p (0,0,1,0)) : G →+ G) Q) = 0
      rw [← map_nsmul, hz, map_zero]
    have ha := scalar_dvd ρ hp cop aux (j p) v.2.2.1 (first _ _ _ _)
    have hb := scalar_dvd ρ hp cop aux (i p * j p) v.2.2.2 (second _ _ _ _)
    simp only [v, product, mul_one, mul_zero, sub_zero, add_zero, zero_add] at ha hb
    obtain ⟨r,hr⟩ := (dvd_add_left hd).mp ha
    obtain ⟨s,hs⟩ := hb
    obtain ⟨t,ht⟩ := hc
    obtain ⟨u,hu⟩ := hd
    refine ⟨coordinates p (r,s,t,u), ?_⟩
    rw [← map_nsmul]
    change coordinates p (a,b,c,d) = coordinates p _
    simp [hr, hs, ht, hu]
  · rintro ⟨w,rfl⟩ Q hz
    rw [map_nsmul]
    change n • (ρ w Q) = 0
    rw [← map_nsmul, hz, map_zero]

/-- The inverse in Equation (4) is exact on this ideal, rather than
returning only its double-annihilator closure. -/
theorem inverse {P : G} (hp : addOrderOf P = n) (pos : 0 < n) (cop : n.Coprime (2*p))
    {x y : ℤ} (ok : valid p n x y) :
    annihilator ρ (kernel ρ (inert p n x y)) = inert p n x y := by
  refine le_antisymm ?_ ((adjunction ρ _ _).mp le_rfl)
  intro a ha
  let γ := generator p x y
  have vanish (Q : G) (hq : n • Q = 0) : ρ (a * bar γ) Q = 0 := by
    rw [map_mul]
    apply ha
    apply (pair_kernel ρ γ n _).mpr
    refine ⟨?_, ?_⟩
    case refine_2 =>
      change n • ((ρ (bar γ) : G →+ G) Q) = 0
      rw [← map_nsmul, hq, map_zero]
    obtain ⟨t,ht⟩ := generator_divides ok
    change (ρ (generator p x y) * ρ (bar (generator p x y))) Q = 0
    rw [← map_mul, ht, map_nsmul]
    change n • ((ρ t : G →+ G) Q) = 0
    rw [← map_nsmul, hq, map_zero]
  exact (member pos ok a).mpr ((torsion_exact ρ hp cop _).mp vanish)

/-- The inverse correspondence for Algorithm 4.79's output also holds
when the new norm is composite. No quotient map is needed. -/
theorem converted_inverse {m : Nat} {P : G} (hp : addOrderOf P = m) (hm : 0 < m)
    (good : m.Coprime (2*p)) (cop : n.Coprime m) {β : order p}
    (h : norm p β.val = (n : ℚ) * m) :
    annihilator ρ (kernel ρ (pair (bar β) m)) = pair (bar β) m := by
  refine le_antisymm ?_ ((adjunction ρ _ _).mp le_rfl)
  intro z hz
  have scalar := scalar_norm β (n*m) (by simpa using h)
  have dead (Q : G) (hq : m • Q = 0) : ρ (z*β) Q = 0 := by
    rw [map_mul]
    apply hz
    apply (pair_kernel ρ _ _ _).mpr
    constructor
    · change (ρ (bar β) * ρ β) Q = 0
      rw [← map_mul, scalar.1, map_natCast, AddMonoid.End.natCast_apply, mul_smul, hq, smul_zero]
    · change m • ((ρ β : G →+ G) Q) = 0
      rw [← map_nsmul, hq, map_zero]
  obtain ⟨w,hw⟩ := (torsion_exact ρ hp good _).mp dead
  have e : n • z = w * bar β := by
    apply cancel hm
    rw [← mul_smul, Nat.mul_comm, ← smul_mul_assoc, ← hw, mul_assoc, scalar.2,
      ← Nat.cast_comm, ← nsmul_eq_mul]
  apply cancel_ideal _ cop
  · rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [nsmul_eq_mul, Nat.cast_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _
      (Set.mem_singleton _)))

end SQIsign.Deuring
