module

public import Foundation.Isogeny.GAHEG.Protocol

/-!
# Active security of GA-HEG

The independent search experiment supplies two public points and a
decision predicate for the first, without a KEM secret or decapsulation
oracle. The probability of a correct measured pair pays a factor q+1.
-/

@[expose] public section

namespace GAHEG

open Isogeny.Hashed FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {G X W : Type} [CommGroup G] [MulAction G X] {b q : Nat}

/-- Fixed-base group action decision predicate. -/
def check (g : G) (i : X × X) : Bool := decide (g • i.1 = i.2)

/-- Only the ciphertext and the answer to a predicate are inspected. -/
def routing (ct : X) (valid : X × X → Bool) : Routing (X × X) X X where
  select i := if valid i then some i.1 else none
  route y := if y = ct then none else some y

/-- Every ciphertext has exactly one matching oracle address. -/
def rows (g : G) : X ↪ X × X := ⟨fun y => (y, g • y), fun _ _ h => congrArg Prod.fst h⟩

theorem exact_routing (g : G) (ct : X) :
    (routing ct (check g)).Exact (locations g ct) (rows g) where
  select := by
    rintro ⟨y, z⟩ u
    change (if check g (y, z) then some y else none) = some u ↔ (u, g • u) = (y, z)
    by_cases e : g • y = z
    · subst z
      simp [check]
      exact eq_comm
    · simp [check, e]
      rintro rfl
      exact e
  lookup y := by
    by_cases h : y = ct <;> simp [locations, routing, h]
    rfl

/-- A mathematical search experiment, independent of the KEM challenge bit.
A successful output records the second public point along with the shared value. -/
abbrev Search (X : Type) := X → X → (X × X → Bool) → PMF (Option (X × X))

/-- Strong computational group action Diffie–Hellman success probability. -/
def success (x : X) (keys coins : PMF G) (B : Search X) :=
  mean keys fun g => mean coins fun r =>
    B (g • x) (r • x) (check g) (some (r • x, g • r • x))

variable [Fintype X] [Fintype W]

/-- Only public inputs and the decision predicate are passed to the simulation. -/
def measured (A : Attack X W b q) : Search X :=
  fun pk ct valid => (routing ct valid).sample (A pk ct)

theorem visits (x : X) (keys coins : PMF G) (A : Attack X W b q) :
    (game x keys coins A).visits =
      ((q + 1 : Nat) : ℝ≥0∞) * success x keys coins (measured A) := by
  simp only [Game.visits, game, PMF.map, mean_bind, Function.comp_apply, mean_pure,
    success, QROM.scale]
  apply congrArg (mean keys)
  funext g
  apply congrArg (mean coins)
  funext r
  have h := (exact_routing g (r • x)).visits (A (g • x) (r • x))
  rw [Fintype.sum_unique] at h
  exact h

/-- Finite QROM distinguishing bound, including arbitrary post-challenge decapsulation. -/
theorem ind_cca (x : X) (keys coins : PMF G) (A : Attack X W b q)
    (m : Nat) (hm : 0 < m) (ε : ℝ≥0∞) (small : ((2 * q : Nat) : ℝ≥0∞) ≤ m * ε) :
    let w := ((q + 1 : Nat) : ℝ≥0∞) * success x keys coins (measured A)
    (game x keys coins A).advantage ≤ ε + ((m + 2 * q : Nat) : ℝ≥0∞) * (w + w) := by
  have h := (game x keys coins A).estimate.bound m hm ε small
  rwa [visits] at h

end
end GAHEG
