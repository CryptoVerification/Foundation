module

public import Foundation.Isogeny.Hashed.Simulation
public import Mathlib.Algebra.Group.Action.Basic

/-!
# Group action hashed Diffie–Hellman NIKE, Fig. 4

A roster names disjoint honest and corrupt identities in an ordered
identity space. A corrupt identity may supply a different public key at
each reveal. Honest public keys and all unordered test keys are released
at once. The adversary can choose adaptively which ones to read.
-/

@[expose] public section

namespace GAHDH

open Isogeny.Hashed Foundation.Probability
open scoped Classical
noncomputable section

/-- Encode the two identities together with their corresponding public keys. -/
abbrev Header (Id X : Type) := (Id × X) × (Id × X)

/-- An input to the key derivation function. -/
abbrev Input (Id X : Type) := Header Id X × X

/-- Fixed honest and corrupt identities, all distinct. -/
abbrev Roster (H C Id : Type) := (H ⊕ C) ↪ Id

/-- Choose an honest user, a corrupt identity and an arbitrary replacement key. -/
abbrev Reveal (H C X : Type) := H × C × X

variable {Id H C G X W : Type} [LinearOrder Id] [CommGroup G] [MulAction G X]
  {b q : Nat} (ρ : Roster H C Id)

/-- Honest identities. -/
def honest (i : H) := ρ (.inl i)

/-- Corrupt identities. -/
def corrupt (j : C) := ρ (.inr j)

omit [LinearOrder Id] in
theorem apart (i : H) (j : C) : honest ρ i ≠ corrupt ρ j := by
  intro e
  cases ρ.injective e

/-- One persistent key per unordered pair of distinct honest identities. -/
abbrev Pair (ρ : Roster H C Id) := {p : H × H // honest ρ p.1 < honest ρ p.2}

/-- Canonical serialization at the level of typed tuples. -/
def header (i j : Id) (a b : X) : Header Id X :=
  if i < j then ((i, a), (j, b)) else ((j, b), (i, a))

theorem reverse {i j : Id} (h : i ≠ j) (a b : X) : header i j a b = header j i b a := by
  rcases lt_or_gt_of_ne h with e | e <;> simp [header, e, not_lt_of_ge e.le]

/-- Each party computes the shared value using only its own secret. -/
def derive (x : X) (hash : Input Id X → BitVec b)
    (i j : Id) (g : G) (peer : X) : BitVec b :=
  hash (header i j (g • x) peer, g • peer)

theorem correct (x : X) (hash : Input Id X → BitVec b)
    {i j : Id} (ne : i ≠ j) (a c : G) :
    derive x hash i j a (c • x) = derive x hash j i c (a • x) := by
  rw [derive, derive, reverse ne, ← mul_smul, ← mul_smul, mul_comm]

/-- Public header of an honest-corrupt reveal. -/
def row (pk : H → X) (r : Reveal H C X) :=
  header (honest ρ r.1) (corrupt ρ r.2.1) (pk r.1) r.2.2

theorem row_injective (pk : H → X) : Function.Injective (row ρ pk) := by
  rintro ⟨i, j, y⟩ ⟨i', j', y'⟩ e
  simp only [row, header] at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e
  · obtain ⟨⟨hi, _⟩, hj, rfl⟩ := e
    rw [Sum.inl.inj (ρ.injective hi), Sum.inr.inj (ρ.injective hj)]
  · exact (apart ρ _ _ e.1.1).elim
  · exact (apart ρ _ _ e.1.1.symm).elim
  · obtain ⟨⟨hj, rfl⟩, hi, _⟩ := e
    rw [Sum.inl.inj (ρ.injective hi), Sum.inr.inj (ρ.injective hj)]

variable (x : X) (g : H → G)

/-- Honest public keys. -/
def publish (i : H) := g i • x

/-- Honest test header. -/
def label (pk : H → X) (p : Pair ρ) : Header Id X :=
  ((honest ρ p.val.1, pk p.val.1), (honest ρ p.val.2, pk p.val.2))

/-- Two honest parties derive a key under this address. -/
def test : Pair ρ ↪ Input Id X where
  toFun p := (label ρ (publish x g) p, g p.val.1 • publish x g p.val.2)
  inj' := by
    intro p p' e
    apply Subtype.ext
    apply Prod.ext
    · exact Sum.inl.inj (ρ.injective (congrArg (fun z => z.1.1.1) e))
    · exact Sum.inl.inj (ρ.injective (congrArg (fun z => z.1.2.1) e))

/-- A reveal uses the actual honest secret on the supplied public key. -/
def rows : Reveal H C X ↪ Input Id X where
  toFun r := (row ρ (publish x g) r, g r.1 • r.2.2)
  inj' _ _ e := row_injective ρ _ (congrArg Prod.fst e)

/-- All honest tests are separated from every allowed reveal by identities alone. -/
def locations : Locations (Input Id X) (Pair ρ) (Reveal H C X) where
  test := test ρ x g
  lookup r := some (rows ρ x g r)
  disjoint r p e := by
    have h : row ρ (publish x g) r = label ρ (publish x g) p :=
      congrArg Prod.fst (Option.some.inj e)
    unfold row header label at h
    split at h
    · exact apart ρ _ _ (congrArg (fun z => z.2.1) h.symm)
    · exact apart ρ _ _ (congrArg (fun z => z.1.1) h.symm)

theorem test_eq (hash : Input Id X → BitVec b) (p : Pair ρ) :
    hash ((locations ρ x g).test p) =
      derive x hash (honest ρ p.val.1) (honest ρ p.val.2) (g p.val.1) (publish x g p.val.2) := by
  rw [derive, header, if_pos p.property]
  rfl

theorem reveal_eq (hash : Input Id X → BitVec b) (r : Reveal H C X) :
    (locations ρ x g).respond hash r =
      some (derive x hash (honest ρ r.1) (corrupt ρ r.2.1) (g r.1) r.2.2) := rfl

end
end GAHDH
