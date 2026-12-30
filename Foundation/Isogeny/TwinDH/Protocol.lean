module

public import Foundation.Isogeny.GAHDH
public import Foundation.Isogeny.Twin.Protocol

/-!
# Group-action twin hashed Diffie-Hellman

Figure 13 of Duman et al. The lower identity supplies the row index
of the shared matrix, so the other participant must transpose.
-/

@[expose] public section

namespace TwinDH

open GAHDH Twin Isogeny.Hashed
open scoped Classical
noncomputable section

/-- The first coordinate has index none. -/
def entry {I X : Type} (k : Key I X) : Option I → X
  | none => k.1
  | some i => k.2 i

/-- The shared matrix includes all cross terms. -/
abbrev Grid (I X : Type) := Option I → Option I → X

/-- Ordered identity-key pairs, then the matrix in row order. -/
abbrev Address (Id I X : Type) := Header Id (Key I X) × Grid I X

variable {Id H C I G X : Type} [LinearOrder Id] [CommGroup G] [MulAction G X]
    (ρ : Roster H C Id)

omit [LinearOrder Id] in
theorem component (x : X) (k : Key I G) (i : Option I) :
    entry (Twin.publish x k) i = entry k i • x := by cases i <;> rfl

/-- Interpret local row calculations in the canonical order of identities. -/
def orient (i j : Id) (z : Grid I X) : Grid I X :=
  if i < j then z else fun r c => z c r

theorem orient_twice (i j : Id) (z : Grid I X) : orient i j (orient i j z) = z := by
  by_cases h : i < j <;> simp [orient, h]

/-- Shared matrix derived from the local secret and the peer's public vector. -/
def shared (i j : Id) (k : Key I G) (pk : Key I X) :=
  orient i j (fun r c => entry k r • entry pk c)

variable (x : X)

/-- Input to key derivation on both honest and adversarial peer keys. -/
def input (i j : Id) (k : Key I G) (pk : Key I X) : Address Id I X :=
  (header i j (Twin.publish x k) pk, shared i j k pk)

theorem agree {i j : Id} (ne : i ≠ j) (a b : Key I G) :
    input x i j a (Twin.publish x b) = input x j i b (Twin.publish x a) := by
  rw [input, input, reverse ne]
  refine Prod.ext rfl ?_
  funext r c
  rcases lt_or_gt_of_ne ne with e | e <;>
    simp [shared, orient, e, not_lt_of_ge e.le, component, ← mul_smul, mul_comm]

theorem correct {b : Nat} (hash : Address Id I X → BitVec b)
    {i j : Id} (ne : i ≠ j) (k u : Key I G) :
    hash (input x i j k (Twin.publish x u)) = hash (input x j i u (Twin.publish x k)) :=
  congrArg hash (agree x ne k u)

variable (keys : H → Key I G)

/-- Addresses for honest pairs. -/
def tests : Pair ρ ↪ Address Id I X where
  toFun p := input x (honest ρ p.val.1) (honest ρ p.val.2)
    (keys p.val.1) (Twin.publish x (keys p.val.2))
  inj' := by
    intro p u h
    simp only [input, header, if_pos p.property, if_pos u.property] at h
    apply Subtype.ext
    exact Prod.ext (Sum.inl.inj (ρ.injective (congrArg (fun z => z.1.1.1) h)))
      (Sum.inl.inj (ρ.injective (congrArg (fun z => z.1.2.1) h)))

/-- Reveals for a fixed set of corrupt identities, each with arbitrary public vectors. -/
def exposed : Reveal H C (Key I X) ↪ Address Id I X where
  toFun r := input x (honest ρ r.1) (corrupt ρ r.2.1) (keys r.1) r.2.2
  inj' _ _ e := row_injective ρ (Twin.publish x ∘ keys) (congrArg Prod.fst e)

/-- Distinct headers keep replacement keys separate from all test keys. -/
def locations : Locations (Address Id I X) (Pair ρ) (Reveal H C (Key I X)) where
  test := tests ρ x keys
  lookup r := some (exposed ρ x keys r)
  disjoint r p e := by
    have h : row ρ (Twin.publish x ∘ keys) r = label ρ (Twin.publish x ∘ keys) p := by
      have h := congrArg Prod.fst (Option.some.inj e)
      change _ = header _ _ _ _ at h
      rw [header, if_pos p.property] at h
      exact h
    unfold row header label at h
    split at h
    · exact apart ρ _ _ (congrArg (fun z => z.2.1) h.symm)
    · exact apart ρ _ _ (congrArg (fun z => z.1.1) h.symm)

end
end TwinDH
