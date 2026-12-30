module

public import Foundation.Isogeny.CTIDH.Batch
public import Foundation.Isogeny.CTIDH.Schedule
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Restricted square-free atomic blocks

Each active batch contributes one selected signed prime class on success.
The two invariants are feasibility of the remaining public budgets and
conservation of the total action including the unapplied suffix.
-/

@[expose] public section

namespace CTIDH.Layout

open Batch Schedule

variable (L : Layout)

/-- A selector per batch, subject only to Algorithm 2's nonzero rule. -/
abbrev Picks := ∀ i, Selector (L.width i)

/-- Deterministic valid selector for every batch. -/
def defaultPicks : L.Picks := fun i => first (L.positive i)

/-- Prime classes indexed by batch and position. -/
abbrev Classes (G : Type) := ∀ i, Fin (L.width i) → G

/-- Unprocessed signed exponents. -/
abbrev Vectors := ∀ i, Fin (L.width i) → ℤ

/-- Current public and private data during Algorithm 2. -/
structure State (X : Type) where
  /-- Public remaining budgets. -/
  budget : Fin L.batches → ℕ
  /-- Residual exponents. -/
  rest : L.Vectors
  /-- Curve after all paid actions so far. -/
  point : X

variable {L} {X G : Type} [CommGroup G]

/-- Product of class elements over all batches. -/
def total (g : L.Classes G) (e : L.Vectors) := ∏ i, element (g i) (e i)

/-- Element represented by the sampled secret. -/
def key (g : L.Classes G) (a : L.Secret) := total g (fun i => (a i).val)

/-- Initial work state with the advertised public budgets. -/
def start (a : L.Secret) (x : X) : L.State X :=
  ⟨L.radius, fun i => (a i).val, x⟩

namespace State

variable (s : L.State X) (pick : L.Picks) (f : Fin L.batches → Bool)

/-- No batch needs more paid operations than its public budget. -/
def Fits : Prop := ∀ i, weight (s.rest i) ≤ s.budget i

theorem start_fits (a : L.Secret) (x : X) : (start a x).Fits := fun i => (a i).property

/-- Updated residual vector. Failed and inactive batches are untouched. -/
def remaining : L.Vectors := fun i =>
  if paid s.budget f i then peel (s.rest i) (pick i (s.rest i)).val else s.rest i

/-- Group contribution of one batch, including failures and dummy actions. -/
def contribution (g : L.Classes G) (i : Fin L.batches) : G :=
  if paid s.budget f i then digit (g i) (s.rest i) (pick i (s.rest i)).val else 1

theorem factor (g : L.Classes G) :
    total g (s.remaining pick f) * (∏ i, s.contribution pick f g i) = total g s.rest := by
  rw [total, total, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold remaining contribution
  split
  · exact peel_element _ _ _
  · rw [mul_one]

variable [MulAction G X]

/-- One logical restricted square-free atomic block, consuming the success flags. -/
def step (g : L.Classes G) : L.State X :=
  ⟨spend s.budget f, s.remaining pick f, (∏ i, s.contribution pick f g i) • s.point⟩

theorem step_fits (g : L.Classes G) (h : s.Fits) : (s.step pick f g).Fits := by
  intro i
  change weight (s.remaining pick f i) ≤ spend s.budget f i
  rw [spend_if, remaining]
  split
  · rw [peel_weight]
    exact Nat.sub_le_sub_right (h i) _
  · exact h i

/-- The result that would be obtained by completing all remaining actions. -/
def target (g : L.Classes G) := total g s.rest • s.point

theorem step_target (g : L.Classes G) : (s.step pick f g).target g = s.target g := by
  change total g (s.remaining pick f) • ((∏ i, s.contribution pick f g i) • s.point) = _
  rw [← mul_smul, factor]
  rfl

theorem done (g : L.Classes G) (h : s.Fits) (h0 : s.budget = 0) :
    s.point = s.target g := by
  have e : s.rest = fun _ _ => 0 := by
    funext i j
    apply zero_of_budget
    simpa [h0] using h i
  simp [target, total, e, element]

end State
end CTIDH.Layout
