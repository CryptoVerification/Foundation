module

public import Foundation.Isogeny.GAHDH.Protocol

/-!
# Active multi-user security game

All honest seeds are sampled independently. The measurement experiment
uses independently sampled test keys, public keys, and one decision
predicate per honest user. The reduction below isolates each honest pair.
-/

@[expose] public section

namespace GAHDH

open Isogeny.Hashed Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {Id H C G X W S : Type} [LinearOrder Id] [CommGroup G] [MulAction G X]
  {b q : Nat} (ρ : Roster H C Id)

/-- A fixed-secret decision predicate for each honest identity. -/
def check (g : G) (y z : X) := decide (g • y = z)

/-- Decode a public header, then check its shared point with a decision oracle. -/
def routing (pk : H → X) (valid : H → X → X → Bool) :
    Routing (Input Id X) (Reveal H C X) (Reveal H C X) where
  select i := (Function.partialInv (row ρ pk) i.1).bind fun r =>
    if valid r.1 r.2.2 i.2 then some r else none
  route := some

theorem exact_routing (x : X) (g : H → G) :
    (routing ρ (publish x g) (fun i => check (g i))).Exact
      (locations ρ x g) (rows ρ x g) where
  select := by
    rintro ⟨h, z⟩ r
    change ((Function.partialInv (row ρ (publish x g)) h).bind fun u =>
      if check (g u.1) u.2.2 z then some u else none) = some r ↔
      (row ρ (publish x g) r, g r.1 • r.2.2) = (h, z)
    simp only [Option.bind_eq_some_iff, (row_injective ρ (publish x g)).isPartialInv _ _,
      check, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨u, e, h⟩
      split at h
      · cases Option.some.inj h
        exact ⟨e, by assumption⟩
      · cases h
    · rintro ⟨h, e⟩
      exact ⟨r, h, if_pos e⟩
  lookup _ := rfl

variable [Fintype X] [Fintype Id] [Fintype W] [Fintype S] [Nonempty S] [Fintype H]
    [Fintype C]

/-- The adversary gets public keys, persistent test keys, and the reveal interface. -/
abbrev Attack (ρ : Roster H C Id) (X W : Type) [Fintype X] [Fintype W] (b q : Nat) :=
  (H → X) → Adversary (Input Id X) (Pair ρ) (Reveal H C X) W b q

variable (x : X) (key : S → G) (A : Attack ρ X W b q)

/-- Distinguish genuine shared keys from one fresh key per honest pair. -/
def game : Game (H → S) (Input Id X) (Pair ρ) (Reveal H C X) W b q where
  sample := uniform (H → S)
  addresses s := locations ρ x (key ∘ s)
  publicCode s := A (publish x (key ∘ s))

/-- The measured-query law, parameterized only by public points and checks. -/
def measured (pk : H → X) (valid : H → X → X → Bool) : PMF (Option (Input Id X)) :=
  (routing ρ pk valid).sample (A pk)

/-- Probability of measuring the hidden address of one fixed pair. -/
def hit (p : Pair ρ) (s : H → S) : ℝ≥0∞ :=
  let g := key ∘ s
  measured ρ A (publish x g) (fun i => check (g i)) (some (test ρ x g p))

theorem visits : (game ρ x key A).visits = ((q + 1 : Nat) : ℝ≥0∞) *
    ∑ p : Pair ρ, mean (uniform (H → S)) (hit ρ x key A p) := by
  rw [← mean_sum, QROM.scale]
  apply congrArg (mean (uniform (H → S)))
  funext s
  exact (exact_routing ρ x (key ∘ s)).visits (A (publish x (key ∘ s)))

end
end GAHDH
