module

public import Foundation.Isogeny.Hashed.Decision

/-!
# Active security for hashed group actions

The address of every permitted classical key request is disjoint from
every test address. Test keys are persistent, including on repeated requests.
-/

@[expose] public section

namespace Isogeny.Hashed

open QROM FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

/-- A set of challenge addresses and the active classical interface. -/
structure Locations (I D R : Type) where
  /-- One distinct address per challenge. -/
  test : D ↪ I
  /-- None denotes an invalid or forbidden request. -/
  lookup : R → Option I
  /-- A classical call can never reveal a test key. -/
  disjoint : ∀ r d, lookup r ≠ some (test d)

/-- A public adversary receives the test keys before making adaptive calls. -/
structure Adversary (I D R W : Type) (b q : Nat) [Fintype I] [Fintype W] where
  /-- Starting basis vector. -/
  idle : Basis I b W
  /-- The code can depend on the supplied keys but never on the hash table. -/
  run : (D → BitVec b) → Decision I b W R
  /-- Branchwise budget for superposition access. -/
  budget : ∀ c, (run c).Queries q

namespace Locations

variable {I D R W : Type} {b q : Nat} [Fintype I] [Fintype D] [Fintype W]
  (L : Locations I D R) (A : Adversary I D R W b q)

/-- Interpret the request under the very same hash as quantum access. -/
def respond (H : I → BitVec b) (r : R) := (L.lookup r).map H

omit [Fintype I] [Fintype D] in
theorem unchanged (H : I → BitVec b) (c : D → BitVec b) :
    L.respond (patch L.test H c) = L.respond H := by
  funext r
  unfold respond
  cases e : L.lookup r with
  | none => rfl
  | some i =>
    have h : marked L.test i = false := by
      simp only [marked, decide_eq_false_iff_not]
      rintro ⟨d, rfl⟩
      exact L.disjoint r d e
    exact congrArg some (patch_miss _ H c _ h).symm

/-- With real keys the adversary receives the values of the shared hash. -/
def real (d : Bool) := mean (uniform (I → BitVec b)) fun H =>
  Decision.prob (L.respond H) H (ket A.idle) (A.run (H ∘ L.test)) d

/-- In the ideal game the test keys are sampled independently. -/
def ideal (d : Bool) := mean (uniform (I → BitVec b)) fun H =>
  mean (uniform (D → BitVec b)) fun c =>
    Decision.prob (L.respond H) H (ket A.idle) (A.run c) d

/-- The ideal query weight sees no test key derived from a secret. -/
def visits := mean (uniform (I → BitVec b)) fun H =>
  mean (uniform (D → BitVec b)) fun c =>
    Decision.weight (L.respond H) H (ket A.idle) (A.run c) (marked L.test)

theorem estimate : Estimate q (L.real A) (L.ideal A) (L.visits A) := by
  have e (d : Bool) : L.real A d = mean (uniform (I → BitVec b)) fun H =>
      mean (uniform (D → BitVec b)) fun c =>
        Decision.prob (L.respond H) (patch L.test H c) (ket A.idle) (A.run c) d := by
    have h := refresh L.test (fun H c =>
      Decision.prob (L.respond H) H (ket A.idle) (A.run c) d)
    simp only [L.unchanged] at h
    exact h
  rw [funext e]
  exact Estimate.average _ fun H => Estimate.average _ fun c =>
    Decision.bound (L.respond H) H A.idle (A.run c) q (A.budget c) _
      (patch L.test H c) (patch_miss _ H c)

theorem visits_le : L.visits A ≤ q := by
  have avg {X : Type} (μ : PMF X) {f : X → ℝ≥0∞} {a} (h : ∀ x, f x ≤ a) :
      mean μ f ≤ a := (mean_mono μ h).trans (mean_const μ _).le
  apply avg
  intro H
  apply avg
  intro c
  exact (QROM.Program.exposure_le H _ _ _ q
    (Decision.budget (L.respond H) _ q (A.budget c)) (ket A.idle)).trans
    (by rw [mass_ket, mul_one])

end Locations

/-- A distribution on secrets is fixed before giving the public data to the code. -/
structure Game (S I D R W : Type) (b q : Nat) [Fintype I] [Fintype W] where
  /-- Honest key generation. -/
  sample : PMF S
  /-- Real test and side-oracle addresses. -/
  addresses : S → Locations I D R
  /-- The protocol instance determines exactly which public data are released. -/
  publicCode : S → Adversary I D R W b q

namespace Game

variable {S I D R W : Type} {b q : Nat} [Fintype I] [Fintype D] [Fintype W]
  (g : Game S I D R W b q)

/-- Output probability with genuine test keys. -/
def real (d : Bool) := mean g.sample fun s => (g.addresses s).real (g.publicCode s) d

/-- Output probability with independent test keys. -/
def ideal (d : Bool) := mean g.sample fun s => (g.addresses s).ideal (g.publicCode s) d

/-- Total query weight in the independent experiment. -/
def visits := mean g.sample fun s => (g.addresses s).visits (g.publicCode s)

/-- Distinguishing advantage without the factor one half. -/
def advantage := gap g.real g.ideal

theorem estimate : Estimate q g.real g.ideal g.visits :=
  Estimate.average _ fun s => (g.addresses s).estimate (g.publicCode s)

theorem visits_le : g.visits ≤ q := (mean_mono _ fun s =>
  (g.addresses s).visits_le (g.publicCode s)).trans (mean_const _ _).le

/-- No computational assumption is needed in the absence of key-hash queries. -/
theorem zero_queries (a : Game S I D R W b 0) : a.advantage = 0 := by
  have v : a.visits = 0 := le_bot_iff.mp (by simpa using a.visits_le)
  have e := a.estimate.bound 1 (by decide) 0 (by simp)
  simpa [v, advantage] using e

end Game
end
end Isogeny.Hashed
