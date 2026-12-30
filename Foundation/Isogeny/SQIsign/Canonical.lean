module

public import Foundation.Isogeny.SQIsign.Response

/-!
# Basis independence of the transmitted response

For fixed isogenies and hint bases, the hidden commitment basis may
be changed arbitrarily. The only remaining ambiguity is the one global
sign removed by Algorithm 3.10.
-/

@[expose] public section

namespace SQIsign.Kani.Packing

variable {C A B T : Type} [AddCommGroup C] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] {q d e : Nat}
    {K : Diamond C A B T q d} {X : C × C} {Y : B × B} {m n : Matrix (e + 2)}

private theorem degree (sum : q + d = 2 ^ e) (odd : Odd q) (positive : 0 < e) :
    Odd d := by
  obtain ⟨a, ha⟩ := odd
  obtain ⟨b, hb⟩ := dvd_pow_self 2 positive.ne'
  exact ⟨b - a - 1, by omega⟩

/-- Clearing the odd auxiliary degree eliminates the commitment and
its private change-of-basis matrix. -/
theorem eliminate (P : Packing K e X Y m) (sum : q + d = 2 ^ e)
    (odd : Odd q) (positive : 0 < e) :
    let W := along K.φ.dual (along K.ψ.dual Y)
    d • act X m = W ∨ d • act X m = -W := by
  intro W
  let Z := act P.points (inverse P.change)
  have h : along K.ψ.map Z = Y ∨ along K.ψ.map Z = -Y := by
    rw [show Z = act P.points (inverse P.change) from rfl, natural]
    exact P.restored (P.unit sum odd positive)
  have k : act X m = along K.φ.dual Z ∨ act X m = -along K.φ.dual Z := by
    rw [show Z = act P.points (inverse P.change) from rfl, natural]
    exact P.challenge
  have eq : d • along K.φ.dual Z = along K.φ.dual (along K.ψ.dual (along K.ψ.map Z)) := by
    simp [along, K.ψ.left]
  have sign : d • along K.φ.dual Z = W ∨ d • along K.φ.dual Z = -W := by
    rw [eq]
    rcases h with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h]; simp [along, W])
  rcases k with k | k
  · rw [k]; exact sign
  · rw [k, smul_neg]
    rcases sign with h | h
    · exact .inr (congrArg Neg.neg h)
    · exact .inl (by rw [h, neg_neg])

private theorem injective (odd : Odd d) (basis : SIDH.Basis C (2 ^ (e+2))) :
    Function.Injective (fun r : Matrix (e+2) => d • act (basis.p,basis.q) r) := by
  intro a b h
  dsimp only at h
  have kill (r : Matrix (e+2)) : (2 ^ (e+2) : Nat) • act (basis.p,basis.q) r = 0 := by
    apply Prod.ext <;> simp [act, smul_add, smul_comm (2 ^ (e+2) : Nat) _,
      basis.left, basis.right]
  apply act_injective basis
  apply sub_eq_zero.mp
  have u := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (show d • (act (basis.p,basis.q) a - act (basis.p,basis.q) b) = 0 from
      by rw [smul_sub, h, sub_self])
  have v := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (show (2 ^ (e+2) : Nat) • (act (basis.p,basis.q) a - act (basis.p,basis.q) b) = 0 from
      by rw [smul_sub, kill, kill, sub_self])
  have dvd := Nat.dvd_gcd u v
  rw [((Nat.coprime_two_right.mpr odd).pow_right _).gcd_eq_one] at dvd
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd

theorem canonical (basis : SIDH.Basis C (2 ^ (e+2)))
    (P : Packing K e (basis.p,basis.q) Y m) (Q : Packing K e (basis.p,basis.q) Y n)
    (sum : q + d = 2 ^ e) (odd : Odd q) (positive : 0 < e) :
    normalize m = normalize n := by
  have inj := injective (degree sum odd positive) basis
  have same : d • act (basis.p,basis.q) m = d • act (basis.p,basis.q) n ∨
      d • act (basis.p,basis.q) m = -(d • act (basis.p,basis.q) n) := by
    rcases P.eliminate sum odd positive with a | a <;>
      rcases Q.eliminate sum odd positive with b | b <;> simp [a,b]
  rcases same with h | h
  · exact congrArg normalize (inj h)
  · have eq : m = fun i => -n i := inj (by
      dsimp only
      rw [negate _ _ Q.bounded, smul_neg, h])
    rw [eq, normalize_neg]

end SQIsign.Kani.Packing
