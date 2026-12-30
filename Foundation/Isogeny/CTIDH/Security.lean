module

public import Foundation.Isogeny.CTIDH.Game
public import Foundation.Crypto.Semantics.Asymptotic.Negligible

/-!
# Passive security for families of CTIDH instances
-/

@[expose] public section

namespace CTIDH

open Foundation.Probability

/-- One security level, including public scheduling randomness. -/
structure Instance where
  /-- Partition sizes and one-norm budgets. -/
  layout : Layout
  /-- Total number of prime degrees. -/
  d : ℕ
  /-- Class group. -/
  G : Type
  /-- Admissible curves. -/
  X : Type
  /-- Curve encodings. -/
  A : Type
  /-- Commutative class multiplication. -/
  [group : CommGroup G]
  /-- Finite class space. -/
  [finite : Fintype G]
  /-- Group action on admissible curves. -/
  [act : MulAction G X]
  /-- Partition and local implementation. -/
  engine : Engine layout G X d
  /-- Wire representation. -/
  codec : CSIDH.Codec X A
  /-- Key-independent complete schedules. -/
  plans : PMF (Session layout)

attribute [instance] Instance.group Instance.finite Instance.act

variable (F : ℕ → Instance)

/-- Randomized observers of public keys, challenge and schedules. -/
abbrev Test := ∀ n, View (F n).layout (F n).A → PMF Bool

/-- Public-key pseudorandomness for the one-norm sampler. -/
def Pseudorandom (allowed : (∀ n, (F n).X → PMF Bool) → Prop) :=
  ∀ T, allowed T → Negligible (fun n => (F n).engine.bias (T n))

/-- Uniform group-action DDH for a specified observer class. -/
def DDH (allowed : (∀ n, CSIDH.Triple (F n).X → PMF Bool) → Prop) :=
  ∀ T, allowed T → Negligible (fun n =>
    CSIDH.ddh (F n).G (F n).engine.action.base (T n))

/-- Charge only the concrete simulations to the corresponding observer classes. -/
theorem secure (allowed : Test F → Prop)
    {points : (∀ n, (F n).X → PMF Bool) → Prop}
    {triples : (∀ n, CSIDH.Triple (F n).X → PMF Bool) → Prop}
    (decision : DDH F triples) (sampling : Pseudorandom F points)
    (visible : ∀ D, allowed D → triples (fun n =>
      Engine.observe (F n).codec (F n).plans (D n)))
    (reachable : ∀ D, allowed D → ∀ first r, points (fun n =>
      (F n).engine.probe (F n).codec (F n).plans (D n) first r)) :
    ∀ D, allowed D → Negligible (fun n =>
      (F n).engine.advantage (F n).codec (F n).plans (D n)) := by
  intro D h
  let cost (i r : Bool) (n : ℕ) :=
    let I := F n
    I.engine.bias (I.engine.probe I.codec I.plans (D n) i r)
  have small (i r : Bool) : Negligible (cost i r) := sampling _ (reachable D h i r)
  let δ n := cost true true n + cost true false n +
    (cost false true n + cost false false n)
  have hδ : Negligible δ :=
    ((small true true).add (small true false)).add ((small false true).add (small false false))
  have hε := decision _ (visible D h)
  apply Negligible.mono _ ((hδ.add hδ).add (hε.add (hδ.add hδ)))
  intro n
  apply Engine.bound _ _ _ _ le_rfl
  intro i r
  change cost i r n ≤ δ n
  cases i <;> cases r
  · exact le_add_left (le_add_left le_rfl)
  · exact le_add_left (le_add_right le_rfl)
  · exact le_add_right (le_add_left le_rfl)
  · exact le_add_right (le_add_right le_rfl)

end CTIDH
