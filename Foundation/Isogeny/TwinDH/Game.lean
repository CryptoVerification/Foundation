module

public import Foundation.Isogeny.TwinDH.Protocol

/-!
# Twin key requests and measurement of the first shared coordinate
-/

@[expose] public section

namespace TwinDH

open GAHDH Twin Isogeny.Hashed FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {Id H C I G X S W : Type} [LinearOrder Id] [CommGroup G] [MulAction G X]
    {b q : Nat} (ρ : Roster H C Id)

/-- Verify each entry of the matrix against the corresponding local key. -/
def validGrid (i j : Id) (valid : Option I → X → X → Bool) (peer : Key I X)
    (z : Grid I X) := ∀ r c, valid r (entry peer c) (orient i j z r c) = true

theorem valid_iff (i j : Id) (k : Key I G) (peer : Key I X) (z : Grid I X) :
    validGrid i j (fun r => check (entry k r)) peer z ↔ shared i j k peer = z := by
  simp only [validGrid, check, decide_eq_true_eq, shared]
  constructor
  · intro h
    have eq : (fun r c => entry k r • entry peer c) = orient i j z := funext fun r => funext (h r)
    rw [eq, orient_twice]
  · rintro rfl
    rw [orient_twice]
    exact fun _ _ => rfl

/-- Recover the request from the header, then check its entire shared matrix. -/
def route (pk : H → Key I X) (valid : H → Option I → X → X → Bool) :
    Routing (Address Id I X) (Reveal H C (Key I X)) (Reveal H C (Key I X)) where
  select z := (Function.partialInv (row ρ pk) z.1).bind fun r =>
    if validGrid (honest ρ r.1) (corrupt ρ r.2.1) (valid r.1) r.2.2 z.2 then some r else none
  route := some

theorem exact_route (x : X) (g : H → Key I G) :
    (route ρ (Twin.publish x ∘ g) (fun a r => check (entry (g a) r))).Exact
      (TwinDH.locations ρ x g) (exposed ρ x g) where
  select := by
    rintro ⟨h, z⟩ r
    change ((Function.partialInv (row ρ (Twin.publish x ∘ g)) h).bind fun u =>
      if validGrid (honest ρ u.1) (corrupt ρ u.2.1)
        (fun j => check (entry (g u.1) j)) u.2.2 z then some u else none) = some r ↔
      (row ρ (Twin.publish x ∘ g) r, shared (honest ρ r.1) (corrupt ρ r.2.1)
        (g r.1) r.2.2) = (h, z)
    simp only [Option.bind_eq_some_iff, (row_injective ρ _).isPartialInv _ _,
      valid_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨u, e, h⟩
      split at h
      · cases Option.some.inj h
        exact ⟨e, by assumption⟩
      · cases h
    · rintro ⟨h, e⟩
      exact ⟨r, h, if_pos e⟩
  lookup _ := rfl

/-- Take the first keys and their common first entry. -/
def first (z : Address Id I X) : GAHDH.Input Id X :=
  (((z.1.1.1, z.1.1.2.1), (z.1.2.1, z.1.2.2.1)), z.2 none none)

theorem first_test (x : X) (g : H → G) (u : H → I → G) (p : Pair ρ) :
    first (tests ρ x (fun i => (g i, u i)) p) = test ρ x g p := by
  change first (input _ _ _ _ _) = _
  unfold input shared orient header
  rw [if_pos p.property, if_pos p.property]
  rfl

/-- Each honest user has a vector of public keys. -/
abbrev Adversary [Fintype Id] [Fintype H] (ρ : Roster H C Id) (I X W : Type)
    [Fintype I] [Fintype X] [Fintype W]
    (b q : Nat) := (H → Key I X) →
    Isogeny.Hashed.Adversary (Address Id I X) (Pair ρ) (Reveal H C (Key I X)) W b q

variable [Fintype H] [Fintype C] [Fintype I] [Fintype Id] [Fintype X] [Fintype W]
    [Fintype S] [Nonempty S] (x : X) (key : S → G) (extra : PMF (H → I → G))
    (A : Adversary ρ I X W b q)

/-- One test per unordered pair, arbitrary reveal calls involving corrupt identities. -/
def game : Game ((H → S) × (H → I → G)) (Address Id I X) (Pair ρ)
    (Reveal H C (Key I X)) W b q where
  sample := (uniform (H → S)).bind fun s => extra.map (s, ·)
  addresses z := TwinDH.locations ρ x (fun i => (key (z.1 i), z.2 i))
  publicCode z := A (fun i => Twin.publish x (key (z.1 i), z.2 i))

/-- Only first-coordinate checks are supplied. All remaining checks use local randomness. -/
def observe : Observe H Id X := fun pk valid => extra.bind fun u =>
  let full := fun i => (pk i, fun j => u i j • x)
  let checks := fun i (j : Option I) => j.elim (valid i) (fun k => check (u i k))
  ((route ρ full checks).sample (A full)).map (Option.map first)

end
end TwinDH
