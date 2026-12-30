module

public import Foundation.Isogeny.Confirmation.Protocol

/-!
# GA-HEG-KC in the two-oracle model

Independently exchange the confirmation and key tables along the graph
of the action. This gives a bound under the strong decision-access assumption.
-/

@[expose] public section

namespace Confirmation

open Isogeny.Hashed FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {G X W : Type} [CommGroup G] [MulAction G X] {b n q v : Nat}

/-- Route permitted decapsulation calls using only public data and a random tag vector. -/
def routing (ct : X) (valid : X × X → Bool) (J : X → BitVec n) :
    Routing (X × X) X (Cipher X n) where
  select := (GAHEG.routing ct valid).select
  route r := if r = (ct, J ct) then none else if J r.1 = r.2 then some r.1 else none

theorem exact_routing (T : X × X → BitVec n) (g : G) (ct : X) :
    (routing ct (GAHEG.check g) (tags T g)).Exact (locations T g ct) (GAHEG.rows g) where
  select := (GAHEG.exact_routing g ct).select
  lookup r := by
    by_cases h : r = (ct, T (ct, g • ct)) <;> by_cases e : T (r.1, g • r.1) = r.2 <;>
      simp [routing, locations, tags, h, e]
    rfl

variable [Fintype X] [Fintype W] (A : Attack X W b n q v)

/-- The same predicate suffices for the two independent ports. -/
def measured : GAHEG.Search X :=
  fun pk ct valid => (uniform (X × X → BitVec n)).bind fun T =>
    (uniform (X → BitVec n)).bind fun J =>
      (routing ct valid J).sample (A.atTable ((GAHEG.routing ct valid).mix T J) pk (ct, J ct))

theorem visits (x : X) (keys coins : PMF G) :
    (game A x keys coins).visits =
      ((q + 1 : Nat) : ℝ≥0∞) * GAHEG.success x keys coins (measured A) := by
  simp only [Game.visits, game, PMF.map, mean_bind, Function.comp_apply, mean_pure,
    GAHEG.success, QROM.scale]
  apply congrArg (mean keys)
  funext g
  apply congrArg (mean coins)
  funext r
  let ct := r • x
  have h := refresh (GAHEG.rows (X := X) g)
    (fun (T : X × X → BitVec n) (J : X → BitVec n) =>
      (routing ct (GAHEG.check g) J).sample (A.atTable T (g • x) (ct, J ct)) (some (ct, g • ct)))
  simp only [(GAHEG.exact_routing g ct).oracle_eq] at h
  have e : measured A (g • x) ct (GAHEG.check g) (some (ct, g • ct)) =
      mean (uniform (X × X → BitVec n)) (fun T =>
        (routing ct (GAHEG.check g) (tags T g)).sample
          (A.atTable T (g • x) (ct, tags T g ct)) (some (ct, g • ct))) := by
    have de : (fun a b : X × X => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (X × X)) := Subsingleton.elim _ _
    rw [de] at h
    refine Eq.trans ?_ h.symm
    simp only [measured, PMF.bind_apply, mean, Kernel.wp, Kernel.state]
  rw [e, QROM.scale]
  apply congrArg (mean _)
  funext T
  have a := (exact_routing T g ct).visits (A.atTable T (g • x) (ct, tags T g ct))
  rw [Fintype.sum_unique] at a
  exact a

/-- The finite loss counts key-hash queries. Tag queries affect the admissibility cost. -/
theorem ind_cca (x : X) (keys coins : PMF G)
    (m : Nat) (hm : 0 < m) (ε : ℝ≥0∞) (small : ((2 * q : Nat) : ℝ≥0∞) ≤ m * ε) :
    let w := ((q + 1 : Nat) : ℝ≥0∞) * GAHEG.success x keys coins (measured A)
    (game A x keys coins).advantage ≤ ε + ((m + 2 * q : Nat) : ℝ≥0∞) * (w + w) := by
  have h := (game A x keys coins).estimate.bound m hm ε small
  rwa [visits] at h

section Family

variable {Group Point Work : Nat → Type} [∀ i, CommGroup (Group i)]
    [∀ i, MulAction (Group i) (Point i)] [∀ i, Fintype (Point i)] [∀ i, Fintype (Work i)]
    {bits size queries checks : Nat → Nat}

/-- Asymptotic security with an explicit closure obligation for the two-port program. -/
theorem secure (base : ∀ i, Point i) (keys coins : ∀ i, PMF (Group i))
    (B : ∀ i, Attack (Point i) (Work i) (bits i) (size i) (queries i) (checks i))
    (poly : PolynomiallyBounded queries)
    {admissible : (∀ i, GAHEG.Search (Point i)) → Prop}
    (hard : GAHEG.Strong base keys coins admissible)
    (closed : admissible (fun i => measured (B i))) :
    Negligible (fun i => (game (B i) (base i) (keys i) (coins i)).advantage) := by
  apply Isogeny.Hashed.secure (fun i => (game (B i) (base i) (keys i) (coins i)).estimate) poly
  simp_rw [visits]
  exact (hard _ closed).mul_polynomial (poly.add (.const 1))

end Family
end
end Confirmation
