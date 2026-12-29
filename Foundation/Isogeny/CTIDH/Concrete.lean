module

public import Foundation.Isogeny.CTIDH.Security
public import Foundation.Isogeny.CSIDH.Protocol

/-!
# CTIDH on the CSIDH Montgomery domain

A partition of the existing prime list supplies one elementary step per
slot. The only geometric inputs are those of CSIDH.Correspondence.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

namespace CTIDH.Concrete
noncomputable section

variable {L : Layout} {P : CSIDH.Parameters} (T : CSIDH.Correspondence P)
  (π : Partition L P.degrees.length)

/-- Use rational Montgomery quotients for positive steps and twist for the inverse. -/
def engine : letI := T.act; Engine L P.Group P.Curve P.degrees.length :=
  letI := T.act
  ⟨T.walk, π⟩

/-- The ideal class product in the original, unbatched prime order. -/
def product (a : L.Secret) : P.Group :=
  ∏ j, P.generators j ^ (a (π.symm j).1).val (π.symm j).2

theorem key_eq (a : L.Secret) :
    letI := T.act
    Layout.key (engine T π).classes a = product π a := by
  let := T.act
  unfold product
  rw [← π.prod_comp, Fintype.prod_sigma]
  let lookup (j : Σ i, Fin (L.width i)) := (a j.1).val j.2
  change _ = ∏ i, ∏ j, P.generators (π ⟨i, j⟩) ^ lookup (π.symm (π ⟨i, j⟩))
  simp only [Equiv.symm_apply_apply]
  rfl

theorem execute (p : L.Plan) (a : L.Secret) (x : P.Curve) :
    letI := T.act
    (engine T π).execute p.pick (Layout.start a x) p.tape =
      some (T.label (product π a * T.label.symm x)) := by
  let := T.act
  rw [Engine.complete _ p, key_eq T π]
  rfl

theorem agreement (pa pb qa qb : L.Plan) (a b : L.Secret) :
    letI := T.act
    let E := engine T π
    ∃ z, E.derive P.codec qa a (E.publish P.codec pb b) = some z ∧
      E.derive P.codec qb b (E.publish P.codec pa a) = some z := by
  let := T.act
  exact Engine.agreement _ _ _ _ _ _ _ _

/-- A concrete instance for the asymptotic reduction. -/
def instanceOf (plans : PMF (Session L)) : Instance where
  layout := L
  d := P.degrees.length
  G := P.Group
  X := P.Curve
  A := ZMod P.p
  group := inferInstance
  finite := T.finite
  act := T.act
  engine := engine T π
  codec := P.codec
  plans := plans

/-- Finite bound for the implemented protocol. The statistical term is on
valid Montgomery coefficients, not representatives of ideal classes. -/
theorem passive (plans : PMF (Session L)) (D : View L (ZMod P.p) → PMF Bool) :
    letI := T.act
    letI := T.finite
    let E := engine T π
    let δ := ENNReal.ofReal (finiteVariation
      (CSIDH.publicLaw P.base E.law) (uniform P.Curve))
    E.advantage P.codec plans D ≤
      (δ + δ) + (CSIDH.ddh P.Group P.base (Engine.observe P.codec plans D) + (δ + δ)) := by
  let := T.act
  let := T.finite
  have h := (engine T π).variation P.codec plans D
  have e : CSIDH.publicLaw (engine T π).action.base (uniform P.Group) =
      uniform P.Curve := T.uniform
  rw [e] at h
  exact h

end
end CTIDH.Concrete
