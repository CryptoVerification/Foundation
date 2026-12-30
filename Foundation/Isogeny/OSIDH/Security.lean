module

public import Foundation.Isogeny.OSIDH.Descent
public import Foundation.Isogeny.CSIDH.Security

/-!
# Passive security of the refined OSIDH transcript

The distributional assumption is on oriented points. Mapping a pair of these
points to the public transcript produces *all* exchanged directions. The
independent challenge is the projection of a uniform oriented point.
-/

@[expose] public section

namespace OSIDH

open Foundation.Probability
open scoped ENNReal
noncomputable section

variable {G E K S : Type} [CommGroup G] [MulAction G E] [Field K] {d n : ℕ}

/-- The complete wire transcript, with explicit failure. -/
abbrev View (d : ℕ) (K : Type) := Option (Public d K) × Option (Public d K) × Option K

/-- Oriented points before disclosure of their horizontal rows. -/
def identity (E : Type) : CSIDH.Codec E E where
  encode := id
  decode := some
  complete _ := rfl
  sound _ _ h := (Option.some.inj h).symm

namespace Graph

variable (A : Graph G E K d)

/-- An action at the terminal level of the tower. -/
def action : CSIDH.Action G E d where
  base := A.base
  prime := A.prime
  forward i x := A.prime i • x
  backward i x := (A.prime i)⁻¹ • x
  positive _ _ := rfl
  negative _ _ := rfl

/-- Reveal both sets of horizontal chains and only the projected challenge. -/
def reveal (r : ℕ) (z : CSIDH.View E) : View d K :=
  (some (A.publish r z.1), some (A.publish r z.2.1), z.2.2.map A.j)

/-- The oriented observer used in the reduction. -/
def simulate (r : ℕ) (D : View d K → PMF Bool) := D ∘ A.reveal r

end Graph

namespace Descent

variable {A : Graph G E K d} {T : Table S K d} (L : Descent A T n)
    [Fintype E] [Nonempty E]

/-- Two independent secret vectors. The real test runs the actual receiver on
the second key. The random test projects an independent uniform oriented point. -/
def game (r : ℕ) (real : Bool) : PMF (View d K) :=
  (uniform (CSIDH.Secret d r)).bind fun s => (uniform (CSIDH.Secret d r)).bind fun t =>
    let first := T.keygen (L.chain A.base) s
    let second := T.keygen (L.chain A.base) t
    if real then PMF.pure (first, second, second.bind (derive T.horizontal s))
    else (uniform E).map fun x => (first, second, some (A.j x))

/-- Distinguishing advantage for a test seeing the real public keys. -/
def advantage (r : ℕ) (D : View d K → PMF Bool) :=
  observerGap (L.game r true) (L.game r false) D

variable [Fintype G] (regular : Function.Bijective (CSIDH.orbit G A.base))

include regular in
theorem game_eq (r : ℕ) (real : Bool) :
    L.game r real = (CSIDH.game A.action (identity E) r real).map (A.reveal r) := by
  have e : CSIDH.publicLaw A.action.base (uniform G) = uniform E :=
    CSIDH.uniform_curve _ regular
  cases real <;>
    simp only [game, CSIDH.game, L.keygen, L.same, Option.bind_some, A.shared, e,
      PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def, Graph.reveal,
      CSIDH.derive, identity, id_eq, Option.map_some, CSIDH.Action.key, CSIDH.Action.walk_eq,
      Bool.false_eq_true, ↓reduceIte, mul_smul] <;> rfl

include regular in
theorem advantage_eq (r : ℕ) (D : View d K → PMF Bool) :
    L.advantage r D = CSIDH.advantage A.action (identity E) r (A.simulate r D) := by
  simp only [advantage, CSIDH.advantage, observerGap, L.game_eq regular, PMF.bind_map,
    Graph.simulate]

include regular in
/-- The single-point tests process oriented points. Admissibility must cover the
production of horizontal rows for both parties in every simulated view. -/
theorem bound (r : ℕ) (D : View d K → PMF Bool) {δ ε : ℝ≥0∞}
    (decision : CSIDH.ddh G A.base (CSIDH.observe (identity E) (A.simulate r D)) ≤ ε)
    (sampling : ∀ i b, CSIDH.bias A.action r
      (CSIDH.probe A.action (identity E) r (A.simulate r D) i b) ≤ δ) :
    L.advantage r D ≤ (δ + δ) + (ε + (δ + δ)) := by
  rw [L.advantage_eq regular]
  exact CSIDH.bound _ _ _ _ decision sampling

include regular in
theorem variation (r : ℕ) (D : View d K → PMF Bool) :
    let δ := ENNReal.ofReal (finiteVariation
      (CSIDH.publicLaw A.base (CSIDH.classes A.action r)) (uniform E))
    L.advantage r D ≤ (δ + δ) +
      (CSIDH.ddh G A.base (CSIDH.observe (identity E) (A.simulate r D)) + (δ + δ)) := by
  apply L.bound regular r D le_rfl
  intro i b
  unfold CSIDH.bias
  rw [show CSIDH.publicLaw A.action.base (uniform G) = uniform E from
    CSIDH.uniform_curve _ regular]
  exact all_observers_bound _ _ _ trivial

end Descent
end
end OSIDH
