module

public import Foundation.Isogeny.CSIDH.Kernel

/-!
# CSIDH over the verified coefficient and ideal types

The remaining geometric input is the class-group correspondence, its compatibility
with twisting, and the Montgomery quotient formula for one rational kernel per
curve and prime. Neither a full walk nor the key-agreement law is an input.
-/

@[expose] public section

namespace CSIDH

open Foundation.Probability
open scoped ENNReal
noncomputable section

/-- Geometric facts used from the ideal-class and isogeny theorems. -/
structure Correspondence (P : Parameters) where
  /-- The orbit bijection for the fixed order. -/
  label : P.Group ≃ P.Curve
  /-- The identity class is represented by y² = x³ + x. -/
  origin : label 1 = P.base
  /-- Twisting at the basepoint corresponds to inversion. -/
  twist : ∀ g, P.twist (label g) = label g⁻¹
  /-- Rational kernel formula for a positive directed prime isogeny. -/
  rational : ∀ i g, ∃ R : P.Point (label g), addOrderOf R = P.degrees.get i ∧
    coefficient (label g).val (P.kernel R (P.degrees.get i)) =
      (label (P.generators i * g)).val

namespace Correspondence

variable {P : Parameters} (T : Correspondence P)

/-- Transport the regular action, without assuming a law for composed walks. -/
@[instance_reducible] def act : MulAction P.Group P.Curve where
  smul g a := T.label (g * T.label.symm a)
  one_smul := by
    intro a
    change T.label (1 * T.label.symm a) = a
    simp
  mul_smul := by
    intro g h a
    change T.label (g * h * T.label.symm a) =
      T.label (g * T.label.symm (T.label (h * T.label.symm a)))
    simp [mul_assoc]

/-- Transfer finiteness from coefficients to classes. -/
@[instance_reducible] def finite : Fintype P.Group := Fintype.ofEquiv P.Curve T.label.symm

theorem quotient_label (i : Fin P.degrees.length) (g : P.Group) :
    P.quotient i (T.label g) = (T.label (P.generators i * g)).val := by
  obtain ⟨R, hr, e⟩ := T.rational i g
  exact (P.quotient_independent hr).trans e

include T in
theorem closed (i : Fin P.degrees.length) (a : P.Curve) : P.Valid (P.quotient i a) := by
  obtain ⟨g, rfl⟩ := T.label.surjective a
  rw [T.quotient_label]
  exact (T.label _).property

/-- One quotient using field arithmetic on a rational kernel. -/
def step (i : Fin P.degrees.length) (a : P.Curve) : P.Curve :=
  ⟨P.quotient i a, T.closed i a⟩

theorem step_label (i : Fin P.degrees.length) (g : P.Group) :
    T.step i (T.label g) = T.label (P.generators i * g) :=
  Subtype.ext (T.quotient_label i g)

/-- The inverse direction uses only a rational step on the twist. -/
theorem reverse (i : Fin P.degrees.length) (g : P.Group) :
    P.twist (T.step i (P.twist (T.label g))) =
      T.label (backward (P.odd i) (P.factor i) * g) := by
  rw [T.twist, T.step_label, T.twist, inverse, mul_inv_rev, inv_inv, mul_comm]
  rfl

/-- Concrete action on the checked coefficient space. -/
def walk : letI := T.act; Action P.Group P.Curve P.degrees.length := by
  letI := T.act
  apply P.action P.base T.step (fun i a => P.twist (T.step i (P.twist a)))
  · intro i y
    obtain ⟨g, rfl⟩ := T.label.surjective y
    change _ = T.label (P.generators i * T.label.symm (T.label g))
    rw [T.label.symm_apply_apply, T.step_label]
  · intro i y
    obtain ⟨g, rfl⟩ := T.label.surjective y
    change _ = T.label (backward (P.odd i) (P.factor i) * T.label.symm (T.label g))
    rw [T.label.symm_apply_apply, T.reverse]

/-- Plug the concrete domain into the passive security theorem. -/
def scheme : Instance where
  d := P.degrees.length
  m := P.m
  G := P.Group
  X := P.Curve
  A := ZMod P.p
  group := inferInstance
  finite := T.finite
  act := T.act
  action := T.walk
  codec := P.codec

/-- The independent challenge is uniform over *valid* coefficients. -/
theorem uniform : publicLaw T.scheme.action.base (Foundation.Probability.uniform T.scheme.G) =
    Foundation.Probability.uniform P.Curve := by
  let : Fintype P.Group := T.finite
  let : MulAction P.Group P.Curve := T.act
  change publicLaw P.base (Foundation.Probability.uniform P.Group) = _
  apply uniform_curve
  have e : orbit P.Group P.base = T.label := by
    funext g
    change T.label (g * T.label.symm P.base) = _
    rw [← T.origin, T.label.symm_apply_apply, mul_one]
  rw [e]
  exact T.label.bijective

/-- Every pair of original secret vectors yields the same accepted coefficient. -/
theorem agreement (a b : Secret P.degrees.length P.m) :
    ∃ s, derive T.scheme.action P.codec a (T.scheme.action.key b).val = some s ∧
      derive T.scheme.action P.codec b (T.scheme.action.key a).val = some s :=
  correct T.scheme.action P.codec a b

/-- The finite bound, with the statistical cost taken on actual public coefficients. -/
theorem passive (D : View (ZMod P.p) → PMF Bool) :
    letI := T.act
    letI := T.finite
    let δ := ENNReal.ofReal (finiteVariation
      (publicLaw P.base (classes T.walk P.m)) (Foundation.Probability.uniform P.Curve))
    advantage T.walk P.codec P.m D ≤
      (δ + δ) + (ddh P.Group P.base (observe P.codec D) + (δ + δ)) := by
  let := T.act
  let := T.finite
  have h := variation T.walk P.codec P.m D
  have e : publicLaw T.walk.base (Foundation.Probability.uniform P.Group) =
      Foundation.Probability.uniform P.Curve := T.uniform
  rw [e] at h
  exact h

end Correspondence
end
end CSIDH
