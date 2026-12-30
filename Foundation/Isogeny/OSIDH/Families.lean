module

public import Foundation.Isogeny.OSIDH.Security

/-!
# Passive security for growing OSIDH families
-/

@[expose] public section

namespace OSIDH

/-- All data and local certificates at one security parameter. -/
structure Instance where
  /-- Number of split primes. -/
  d : ℕ
  /-- Secret coordinate radius. -/
  r : ℕ
  /-- Number of non-tabulated vertical levels. -/
  n : ℕ
  /-- Terminal class group. -/
  G : Type
  /-- Oriented curves. -/
  E : Type
  /-- Field of public invariants. -/
  K : Type
  /-- Shallow orientation labels. -/
  S : Type
  /-- Class group structure. -/
  [group : CommGroup G]
  /-- Finite class group. -/
  [finite : Fintype G]
  /-- Finite set of oriented curves. -/
  [curves : Fintype E]
  /-- Field arithmetic. -/
  [field : Field K]
  /-- Oriented action. -/
  [action : MulAction G E]
  /-- Modular correspondences and projected steps. -/
  A : Graph G E K d
  /-- Public table for key generation. -/
  T : Table S K d
  /-- Valid private ladders. -/
  L : Descent A T n
  /-- The sampled oriented domain is a single free orbit. -/
  regular : Function.Bijective (CSIDH.orbit G A.base)

attribute [instance] Instance.group Instance.finite Instance.curves Instance.field Instance.action

instance (I : Instance) : Nonempty I.E := ⟨I.A.base⟩

/-- Pre-disclosure action for the general uniform-group reduction. -/
def Instance.oriented (I : Instance) : CSIDH.Instance where
  d := I.d
  m := I.r
  G := I.G
  X := I.E
  A := I.E
  action := I.A.action
  codec := identity I.E

variable (F : ℕ → Instance)

/-- Tests on both full public keys and the challenge invariant. -/
abbrev Test := ∀ n, View (F n).d (F n).K → PMF Bool

/-- Produce the entire public transcript inside the oriented distinguisher. -/
def expand (D : Test F) : CSIDH.Test (fun n => (F n).oriented) :=
  fun n => (F n).A.simulate (F n).r (D n)

/-- Negligible passive advantage under oriented DDH and public-point
pseudorandomness for the indicated tests. -/
theorem secure (allowed : Test F → Prop)
    {points : (∀ n, (F n).E → PMF Bool) → Prop}
    {triples : (∀ n, CSIDH.Triple (F n).E → PMF Bool) → Prop}
    (decision : CSIDH.DDH (fun n => (F n).oriented) triples)
    (sampling : CSIDH.Pseudorandom (fun n => (F n).oriented) points)
    (visible : ∀ D, allowed D → triples (fun n =>
      CSIDH.observe (identity (F n).E) (expand F D n)))
    (localTests : ∀ D, allowed D → ∀ i b, points (fun n =>
      CSIDH.probe (F n).A.action (identity (F n).E) (F n).r (expand F D n) i b)) :
    ∀ D, allowed D → Negligible (fun n => (F n).L.advantage (F n).r (D n)) := by
  intro D h
  simp_rw [fun n => (F n).L.advantage_eq (F n).regular (F n).r (D n)]
  let M := fun n => (F n).oriented
  have aux := CSIDH.secure M (fun B => B = expand F D) decision sampling
    (by rintro _ rfl; exact visible D h) (by rintro _ rfl; exact localTests D h)
  exact aux (expand F D) rfl

end OSIDH
