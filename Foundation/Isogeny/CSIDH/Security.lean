module

public import Foundation.Isogeny.CSIDH.Reduction
public import Foundation.Crypto.Semantics.Asymptotic.Negligible

/-!
# Passive security for families of class-group actions

Explicit observer families keep a computational assumption separate from
an arbitrary statistical statement about all functions.
-/

@[expose] public section

namespace CSIDH

open Foundation.Probability
open scoped ENNReal

/-- Parameters at one security level. -/
structure Instance where
  /-- Number of coordinates. -/
  d : ℕ
  /-- Maximum absolute coordinate value. -/
  m : ℕ
  /-- Acting group. -/
  G : Type
  /-- Space of admissible curves. -/
  X : Type
  /-- Public coefficient type. -/
  A : Type
  /-- Commutative group law. -/
  [group : CommGroup G]
  /-- Finiteness for uniform sampling. -/
  [finite : Fintype G]
  /-- Action on valid curves. -/
  [act : MulAction G X]
  /-- Public parameters and elementary steps. -/
  action : Action G X d
  /-- Curve representation. -/
  codec : Codec X A

attribute [instance] Instance.group Instance.finite Instance.act

variable (F : ℕ → Instance)

/-- Families of randomized public transcript observers. -/
abbrev Test := ∀ n, View (F n).A → PMF Bool

/-- Public-curve pseudorandomness against the specified class. -/
def Pseudorandom (allowed : (∀ n, (F n).X → PMF Bool) → Prop) : Prop :=
  ∀ T, allowed T → Negligible (fun n => bias (F n).action (F n).m (T n))

/-- Decisional Diffie–Hellman for the uniform group action. -/
def DDH (allowed : (∀ n, Triple (F n).X → PMF Bool) → Prop) : Prop :=
  ∀ D, allowed D → Negligible (fun n => ddh (F n).G (F n).action.base (D n))

/-- For each protocol observer, certify admissibility of the curve tests separately.
No computation time is assigned to an arbitrary action or encoding function. -/
theorem secure (allowed : Test F → Prop)
    {points : (∀ n, (F n).X → PMF Bool) → Prop}
    {triples : (∀ n, Triple (F n).X → PMF Bool) → Prop}
    (decision : DDH F triples) (sampling : Pseudorandom F points)
    (visible : ∀ D, allowed D → triples (fun n => observe (F n).codec (D n)))
    (reachable : ∀ D, allowed D → ∀ first r, points (fun n =>
      probe (F n).action (F n).codec (F n).m (D n) first r)) :
    ∀ D, allowed D → Negligible (fun n =>
      advantage (F n).action (F n).codec (F n).m (D n)) := by
  intro D h
  let cost (i r : Bool) (n : ℕ) :=
    let P := F n
    bias P.action P.m (probe P.action P.codec P.m (D n) i r)
  have small (i r : Bool) : Negligible (cost i r) := sampling _ (reachable D h i r)
  let δ (n : ℕ) := cost true true n + cost true false n +
    (cost false true n + cost false false n)
  have hδ : Negligible δ :=
    ((small true true).add (small true false)).add ((small false true).add (small false false))
  have hε := decision _ (visible D h)
  apply Negligible.mono _ ((hδ.add hδ).add (hε.add (hδ.add hδ)))
  intro n
  apply bound _ _ _ _ le_rfl
  intro i r
  change cost i r n ≤ δ n
  cases i <;> cases r
  · exact le_add_left (le_add_left le_rfl)
  · exact le_add_left (le_add_right le_rfl)
  · exact le_add_right (le_add_left le_rfl)
  · exact le_add_right (le_add_right le_rfl)

end CSIDH
