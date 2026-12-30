module

public import Foundation.SQIsign.Reduction.Clock

/-!
# Local simulation rules for bounded state machines

Only the initial transition, a single step and output projection need
machine certificates. A decreasing rank and a preserved conditional law
justify iteration, including padding after an early stop.
-/

@[expose] public section

namespace SQIsign.Reduction

open CHK.PPT Foundation.Probability
open scoped ENNReal
noncomputable section

/-- Three pieces of uniform code. -/
structure Phase where
  /-- Prepare the state. -/
  start : Code
  /-- One transition, including a self-loop on halted states. -/
  step : Code
  /-- Read the final value. -/
  finish : Code

/-- Compile a bounded phase using the static source clock. -/
def Phase.compile (p : Phase) (source : Code) : Code :=
  .seq p.start (.seq (clock source p.step) p.finish)

/-- Initialization and finalization each contribute one local error. -/
def cost (t : Nat) (ε : ℝ≥0∞) := ε + (t * ε + ε)

variable {X Y : Type}

/-- A local invariant. The state type can include the well-formedness
invariants needed for a single instruction on a reachable configuration. -/
structure Phase.Spec (p : Phase) (source : Code) (n : Nat)
    (input : X → Cell) (output : Y → Cell) (f : X → PMF Y) (ε : ℝ≥0∞) where
  /-- Finite representations of reachable states. -/
  State : Type
  /-- Machine layout. -/
  encode : State → Cell
  /-- Initial configuration. -/
  init : X → State
  /-- One ideal transition. -/
  move : State → PMF State
  /-- Output register. -/
  read : State → Y
  /-- Conditional distribution of the final result. -/
  residual : State → PMF Y
  /-- Remaining transitions before the state is terminal. -/
  rank : State → Nat
  /-- Initial value of the invariant. -/
  initial : ∀ x, residual (init x) = f x
  /-- Initial rank fits the source budget. -/
  fits : ∀ x, rank (init x) ≤ source.time n
  /-- Every supported step decreases a positive rank. -/
  decreases : ∀ s t, t ∈ (move s).support → rank t ≤ rank s - 1
  /-- Preserve the invariant on average over one step. -/
  stable : ∀ s, (move s).bind residual = residual s
  /-- At zero rank the register contains the actual value. -/
  terminal : ∀ s, rank s = 0 → PMF.pure (read s) = residual s
  /-- Code for deterministic initialization. -/
  enter : ∀ x, Run n p.start (input x) encode (PMF.pure (init x)) ε
  /-- Code for a single transition. -/
  advance : ∀ s, Run n p.step (encode s) encode (move s) ε
  /-- Code for reading the result. -/
  leave : ∀ s, Run n p.finish (encode s) output (PMF.pure (read s)) ε

namespace Phase.Spec

variable {p : Phase} {source : Code} {n : Nat} {input : X → Cell} {output : Y → Cell}
    {f : X → PMF Y} {ε : ℝ≥0∞} (B : p.Spec source n input output f ε)

theorem law (t : Nat) (s : B.State) (h : B.rank s ≤ t) :
    (walk B.move t s).map B.read = B.residual s := by
  induction t generalizing s with
  | zero =>
    rw [walk, PMF.pure_map]
    exact B.terminal s (by omega)
  | succ t ih =>
    rw [walk, PMF.map_bind]
    refine Eq.trans ?_ (B.stable s)
    apply bind_congr_of_support
    intro u hu
    have := B.decreases s u hu
    exact ih u (by omega)

include B in
theorem run (x : X) : Run n (p.compile source) (input x) output
    (f x) (cost (source.time n) ε) := by
  have steps (s : B.State) := (clock_run source p.step B.advance s).seq
    (f := fun t => PMF.pure (B.read t)) B.leave
  have r := (B.enter x).seq (f := fun s => (walk B.move (source.time n) s).map B.read)
    (p := p.start) (q := .seq (clock source p.step) p.finish)
    (d := output) (b := source.time n * ε + ε) steps
  rw [PMF.pure_bind, B.law _ _ (B.fits x), B.initial] at r
  exact r

end Phase.Spec
end
end SQIsign.Reduction
