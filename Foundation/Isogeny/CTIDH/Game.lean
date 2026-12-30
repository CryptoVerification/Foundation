module

public import Foundation.Isogeny.CTIDH.Engine
public import Foundation.Isogeny.CSIDH.Reduction

/-!
# Passive CTIDH game with public schedules

The same public plan distribution is used in both games, independently of
the two secret keys. The observer sees all three public traces.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

namespace CTIDH
noncomputable section

/-- Independent of the private keys. The three plans may be correlated. -/
structure Session (L : Layout) where
  /-- Alice's public action. -/
  alice : L.Plan
  /-- Bob's public action. -/
  bob : L.Plan
  /-- Alice's shared action. -/
  shared : L.Plan

/-- Public active sets and success events for the three calls. -/
abbrev Log (L : Layout) := Trace L.batches × Trace L.batches × Trace L.batches

/-- Observation includes encoded keys, a challenge and the public traces. -/
abbrev View (L : Layout) (A : Type) := Log L × CSIDH.View A

variable {L : Layout} {G X A : Type} [CommGroup G] [MulAction G X] {d : ℕ}

/-- Replay the public schedule without any secret exponents. -/
def Session.log (p : Session L) : Log L :=
  (Schedule.trace L.radius p.alice.tape, Schedule.trace L.radius p.bob.tape,
    Schedule.trace L.radius p.shared.tape)

namespace Engine

variable (E : Engine L G X d) (C : CSIDH.Codec X A) (plans : PMF (Session L))

/-- Actual class law of CTIDH's product of signed integer balls. -/
def law := L.keygen.map (Layout.key E.classes)

variable [Fintype G]

/-- One honest session with either the encoded shared curve or an
independent uniform point in the base orbit. -/
def sessionGame (p : Session L) (real : Bool) : PMF (View L A) :=
  L.keygen.bind fun a => L.keygen.bind fun b =>
    let u := E.publish C p.alice a
    let v := E.publish C p.bob b
    if real then PMF.pure (p.log, u, v, E.derive C p.shared a v)
    else (CSIDH.publicLaw E.action.base (uniform G)).map fun y =>
      (p.log, u, v, some (C.encode y))

/-- Sample public schedules independently before sampling the private keys. -/
def game (r : Bool) : PMF (View L A) := plans.bind fun p => E.sessionGame C p r

/-- Encoded triple with an independently simulated log. -/
def present (t : CSIDH.Triple X) : PMF (View L A) :=
  plans.map fun p => (p.log, CSIDH.present C t)

theorem session_eq (p : Session L) (r : Bool) :
    E.sessionGame C p r =
      (CSIDH.triples E.action.base E.law E.law r).map
        (fun t => (p.log, CSIDH.present C t)) := by
  cases r <;>
    simp only [sessionGame, derive, publish, C.complete, Option.map_some, Bool.false_eq_true,
      ↓reduceIte, walk_eq, CSIDH.triples, law, PMF.map_bind, PMF.bind_map, PMF.pure_map,
      PMF.map_comp, Function.comp_def, CSIDH.present, mul_smul]

theorem game_eq (r : Bool) :
    E.game C plans r =
      (CSIDH.triples E.action.base E.law E.law r).bind (present C plans) := by
  simp only [game, session_eq, PMF.map]
  rw [PMF.bind_comm plans]
  rfl

variable (D : View L A → PMF Bool)

/-- Public traces are simulated from the plan law with no access to either key. -/
def observe (t : CSIDH.Triple X) := (present C plans t).bind D

/-- Difference in acceptance probabilities in the two passive games. -/
def advantage := observerGap (E.game C plans true) (E.game C plans false) D

theorem advantage_eq :
    E.advantage C plans D =
      observerGap (CSIDH.triples E.action.base E.law E.law true)
        (CSIDH.triples E.action.base E.law E.law false) (observe C plans D) := by
  rw [advantage, game_eq, game_eq, observerGap_bind]
  rfl

/-- A one-curve test for a single sampler switch. -/
def probe (first r : Bool) (u : X) : PMF Bool :=
  (if first then CSIDH.left E.action.base E.law r u
    else CSIDH.right E.action.base (uniform G) r u).bind (observe C plans D)

/-- Distinguishing the CTIDH public key from a uniform orbit point. -/
def bias (F : X → PMF Bool) :=
  observerGap (CSIDH.publicLaw E.action.base E.law)
    (CSIDH.publicLaw E.action.base (uniform G)) F

theorem bound {ε δ : ℝ≥0∞}
    (decision : CSIDH.ddh G E.action.base (observe C plans D) ≤ ε)
    (sampling : ∀ first r, E.bias (E.probe C plans D first r) ≤ δ) :
    E.advantage C plans D ≤ (δ + δ) + (ε + (δ + δ)) := by
  let T := observe C plans D
  let S := CSIDH.triples E.action.base E.law E.law
  let U := CSIDH.triples E.action.base (uniform G) (uniform G)
  have h (r) : observerGap (S r) (U r) T ≤ δ + δ :=
    (CSIDH.switch E.action.base E.law (uniform G) r T).trans
      (add_le_add (sampling true r) (sampling false r))
  rw [advantage_eq]
  have tri (a b c : PMF (CSIDH.Triple X)) :
      observerGap a c T ≤ observerGap a b T + observerGap b c T :=
    probabilityGap.triangle _ _ _
  apply (tri (S true) (U true) (S false)).trans
  apply add_le_add (h true)
  apply (tri (U true) (U false) (S false)).trans
  apply add_le_add decision
  rw [observerGap, probabilityGap.comm]
  exact h false

theorem variation [Fintype X] :
    let δ := ENNReal.ofReal (finiteVariation (CSIDH.publicLaw E.action.base E.law)
      (CSIDH.publicLaw E.action.base (uniform G)))
    E.advantage C plans D ≤
      (δ + δ) + (CSIDH.ddh G E.action.base (observe C plans D) + (δ + δ)) :=
  E.bound C plans D le_rfl fun _ _ => all_observers_bound _ _ _ trivial

end Engine
end
end CTIDH
