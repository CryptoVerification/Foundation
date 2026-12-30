module

public import Foundation.Isogeny.SeaSign.Acceptance
public import Foundation.Isogeny.SeaSign.Asymptotic
public import Foundation.Isogeny.SeaSign.DegreeThree

/-!
# SeaSign on the CSIDH-512 Montgomery domain

A single correspondence certificate connects the integer boxes to directed
prime isogenies, and suffices for the nontrivial-step entropy bound.
-/

@[expose] public section

namespace SeaSign

open CSIDH Foundation.Probability
open scoped ENNReal
noncomputable section

/-- The CSIDH parameters and t independent challenge bits. -/
def montgomery {D : Parameters} (C : Correspondence D) (t : Nat) : Suite where
  n := D.degrees.length
  t := t
  B := D.m
  G := D.Group
  group := inferInstance
  Curve := D.Curve
  action := C.act
  prime := D.generators
  base := D.base

variable {D : Parameters} (C : Correspondence D) (t : Nat)

/-- Concrete CSIDH steps implement key generation. -/
theorem publish_walk (a : (montgomery C t).Secret) :
    letI := C.act
    (montgomery C t).publish a = C.walk.key a := by
  let := C.act
  erw [Action.key, Action.walk_eq]
  rfl

/-- The same steps implement each commitment on the wide box. -/
theorem ephemeral_walk (f : (montgomery C t).Nonce) (j : Fin t) :
    letI := C.act
    (montgomery C t).ephemeral f j = C.walk.walk (f j) D.base := by
  let := C.act
  erw [Action.walk_eq]
  rfl

/-- The verifier starts at the public coefficient for bit one and at
the zero coefficient for bit zero. -/
theorem recover_walk (x : D.Curve) (σ : (montgomery C t).Signature) (j : Fin t) :
    letI := C.act
    (montgomery C t).recover x σ j =
      C.walk.walk (σ.1 j) (if σ.2 j then x else D.base) := by
  let := C.act
  erw [Action.walk_eq]
  rfl

private theorem step_ne {p l : Nat} [NeZero p] (large : 9 < p)
    (degree : l = 3) (odd : Odd l) (factor : l ∣ p + 1) : forward odd factor ≠ 1 := by
  subst l
  exact nontrivial large odd factor

/-- The degree-three class moves the base under the orbit bijection. -/
theorem first_moves (i : Fin D.degrees.length) (zero : i.val = 0)
    (degree : D.degrees.get i = 3) (large : 9 < D.p) : (montgomery C t).Moves := by
  refine ⟨i, zero, ?_⟩
  change C.label (D.generators i * C.label.symm D.base) ≠ D.base
  rw [← C.origin, C.label.symm_apply_apply, mul_one]
  exact C.label.injective.ne (step_ne large degree (D.odd i) (D.factor i))

namespace Level512

/-- CSIDH-512, 74 coordinates of radius five, and 128 parallel rounds. -/
abbrev basic (T : Correspondence CSIDH.Level512.params) := montgomery T 128

variable (T : Correspondence CSIDH.Level512.params)

/-- Exact box parameters of the basic example in §3.2. -/
theorem sizes : (basic T).radius = 47360 ∧ (basic T).wide = 47365 := by
  have n : (basic T).n = 74 := rfl
  have t : (basic T).t = 128 := rfl
  have b : (basic T).B = 5 := rfl
  rw [Shape.wide, Shape.radius, n, t, b]
  decide +kernel

theorem moves : (basic T).Moves :=
  first_moves T 128 ⟨0, by decide +kernel⟩ rfl rfl (by decide +kernel)

/-- No extra mixing or uniformity premise is needed for the commitment term. -/
theorem spread : (basic T).Spread ((47366 / 94731 : ℝ≥0∞) ^ 128) := by
  have h := (basic T).spread (moves T)
  rw [(sizes T).2] at h
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at h
  exact h

/-- Finite EUF-CMA bound for the basic parameter choice of §3.2. -/
theorem bound {M : Type} (A : (basic T).Curve → (basic T).Attack M) (h q : Nat)
    {η : ℝ≥0∞} (budget : ∀ x, (basic T).Bounded (A x) h q)
    (hard : (basic T).advantage ((basic T).reduction A h q) +
      ((2 ^ 128 : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb ((basic T).game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * η +
      q * (((h + q : Nat) : ℝ≥0∞) * (47366 / 94731 : ℝ≥0∞) ^ 128) :=
  (basic T).bound _ h q budget (spread T) hard

end Level512
end
end SeaSign
