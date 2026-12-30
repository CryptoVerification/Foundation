module

public import Foundation.Isogeny.GAHEG

/-!
# Group-action twin hashed ElGamal

Figure 12 of Duman et al. with a nonempty public vector. One entry is
distinguished in the proof. The tail has an arbitrary independent law.
-/

@[expose] public section

namespace Twin

open Isogeny.Hashed Foundation.Probability
open scoped Classical
noncomputable section

/-- A vector of length one plus the cardinality of the index type. -/
abbrev Key (I X : Type) := X × (I → X)

/-- The ephemeral point, followed by the vector of shared points. -/
abbrev Input (I X : Type) := X × Key I X

variable {G I X W : Type} [CommGroup G] [MulAction G X] {b q : Nat}

/-- Apply each secret to the same base. -/
def publish (x : X) (k : Key I G) : Key I X := (k.1 • x, fun i => k.2 i • x)

/-- The sender uses just one ephemeral group element. -/
def encaps (x : X) (H : Input I X → BitVec b) (pk : Key I X) (r : G) :=
  (r • x, H (r • x, r • pk.1, fun i => r • pk.2 i))

/-- Each receiver component acts on the same ciphertext. -/
def decaps (H : Input I X → BitVec b) (sk : Key I G) (ct : X) := H (ct, publish ct sk)

theorem correct (x : X) (H : Input I X → BitVec b) (k : Key I G) (r : G) :
    decaps H k (encaps x H (publish x k) r).1 = (encaps x H (publish x k) r).2 := by
  simp only [decaps, encaps, publish, ← mul_smul, mul_comm r]

/-- Valid decapsulation rows. -/
def rows (k : Key I G) : X ↪ Input I X :=
  ⟨fun y => (y, publish y k), fun _ _ h => congrArg Prod.fst h⟩

/-- One challenge with all other points available for decapsulation. -/
def locations (k : Key I G) (ct : X) : Locations (Input I X) Unit X where
  test := ⟨fun _ => rows k ct, fun _ _ _ => Subsingleton.elim _ _⟩
  lookup y := if y = ct then none else some (rows k y)
  disjoint y d := by
    split
    · simp
    next h => exact fun eq => h ((rows k).injective (Option.some.inj eq))

theorem answer (H : Input I X → BitVec b) (k : Key I G) (ct y : X) :
    (locations k ct).respond H y = if y = ct then none else some (decaps H k y) := by
  by_cases e : y = ct <;> simp [Locations.respond, locations, e, decaps, rows]
  rfl

/-- Check the first component by a predicate and the others from local coins. -/
def routing (ct : X) (valid : X × X → Bool) (u : I → G) : Routing (Input I X) X X where
  select z := if valid (z.1, z.2.1) ∧ (fun i => u i • z.1) = z.2.2 then some z.1 else none
  route y := if y = ct then none else some y

theorem exact_routing (k : Key I G) (ct : X) :
    (routing ct (GAHEG.check k.1) k.2).Exact (locations k ct) (rows k) where
  select := by
    rintro ⟨y, z, t⟩ v
    simp only [routing, GAHEG.check, decide_eq_true_eq, rows, Function.Embedding.coeFn_mk,
      publish, Prod.mk.injEq]
    split
    next h =>
      rw [Option.some.injEq]
      exact ⟨fun e => by subst v; exact ⟨rfl, h⟩, fun e => e.1.symm⟩
    next h =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨rfl, e⟩
      exact h e
  lookup y := by
    by_cases e : y = ct <;> simp [locations, routing, e]

variable [Fintype I] [Fintype X] [Fintype W]

/-- A distinguisher receives the full public vector and the challenge ciphertext. -/
abbrev Attack (I X W : Type) [Fintype I] [Fintype X] [Fintype W] (b q : Nat) :=
  Key I X → X → Adversary (Input I X) Unit X W b q

/-- The first key, tail and ephemeral element are sampled independently. -/
def game (x : X) (key coins : PMF G) (extra : PMF (I → G)) (A : Attack I X W b q) :
    Game (G × G × (I → G)) (Input I X) Unit X W b q where
  sample := key.bind fun g => coins.bind fun r => extra.map fun u => (g, r, u)
  addresses z := locations (z.1, z.2.2) (z.2.1 • x)
  publicCode z := A (publish x (z.1, z.2.2)) (z.2.1 • x)

end
end Twin
