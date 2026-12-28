module

public import Foundation.Crypto.Core.Goal

/-!
# Quantitative loss bounds

An `AdvantageBound` transforms an advantage at a fixed security parameter. Identity and
composition track how successive reductions affect the bound.
-/

@[expose] public section

open scoped ENNReal

/-- A monotone upper bound on an advantage, parameterized by the security parameter. -/
structure AdvantageBound where
  /-- Transform an advantage bound at a fixed security parameter. -/
  eval : Nat → ℝ≥0∞ → ℝ≥0∞
  /-- Increasing the input bound cannot decrease the output bound. -/
  monotone : ∀ n, Monotone (eval n)

namespace AdvantageBound

/-- The bound that leaves the advantage unchanged. -/
def id : AdvantageBound where
  eval := fun _ x => x
  monotone := by
    intro _ _ _ h
    exact h

/-- Apply `g` first, then `f`. -/
def comp (f g : AdvantageBound) : AdvantageBound where
  eval := fun n x => f.eval n (g.eval n x)
  monotone := by
    intro n x y h
    exact f.monotone n (g.monotone n h)

end AdvantageBound
