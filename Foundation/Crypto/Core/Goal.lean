module

public import Mathlib.Data.ENNReal.Basic

/-!
# Quantitative security goals

A `CryptoGoal` specifies instances, adversaries and the advantage being measured. Reindexing
changes the instance space by pulling back this data.
-/

@[expose] public section

open scoped ENNReal

universe u

/-- A security goal with an advantage for each adversary and instance. -/
structure CryptoGoal where
  /-- Public instances indexed by the security parameter. -/
  Instance : Nat → Type u
  /-- Adversaries for a particular instance at parameter `n`. -/
  Adversary : (n : Nat) → Instance n → Type u
  /-- Success advantage of the chosen adversary on that instance. -/
  advantage : (n : Nat) → (I : Instance n) → Adversary n I → ℝ≥0∞

namespace CryptoGoal

/-- Evaluate `P` on a new instance domain `X` by mapping each instance into
`P.Instance`. The adversary and advantage are those of `P` at the mapped
instance. -/
def reindex (P : CryptoGoal.{u}) (X : Nat → Type u)
    (f : ∀ n, X n → P.Instance n) : CryptoGoal.{u} where
  Instance := X
  Adversary := fun n x => P.Adversary n (f n x)
  advantage := fun n x A => P.advantage n (f n x) A

theorem reindex_id (P : CryptoGoal.{u}) :
    P.reindex P.Instance (fun _ I => I) = P := by
  cases P
  rfl

end CryptoGoal
