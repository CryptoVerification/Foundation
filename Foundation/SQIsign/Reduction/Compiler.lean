module

public import Foundation.SQIsign.Reduction.Bank

/-!
# Finite reduction programs

The first stage executes once, including its choice of position. The two
response runs receive the same saved cell and draw separate verifier coins.
The witness arithmetic remains a backend primitive.
-/

@[expose] public section

namespace SQIsign.Reduction

open CHK.PPT Foundation.Probability FiatShamir
open scoped ENNReal
noncomputable section

/-- Instruction fragments shared by both reductions. -/
structure Parts where
  /-- Approximate sampling of a slot among 0 through the source clock. -/
  choose : Code
  /-- Simulate one transcript from a key and a hint. -/
  simulate : Code
  /-- Suspend the source at the selected position. -/
  suspend : Phase
  /-- Draw challenge bits. -/
  challenge : Code
  /-- Continue the saved execution with a supplied challenge. -/
  resume : Phase
  /-- Check one trial, including failure. -/
  check : Code
  /-- Backend implementation of the supplied two-opening map. -/
  combine : Code

namespace Parts

variable (B : Parts) (p : Code)

/-- Retain the view while choosing the slot. -/
def start : Code := .seq (.pair .input B.choose) (B.suspend.compile p)

/-- The challenge is retained for the final arithmetic or verification call. -/
def trial : Code :=
  .seq (.pair .input B.challenge) (.pair (.snd .input) (B.resume.compile p))

/-- Observer on an encoded key and transcript batch. -/
def observer : Code :=
  .seq (B.start p) (.seq (.pair .input (B.trial p)) B.check)

/-- Solver on an encoded key and hint batch. No second copy of the first stage. -/
def solver : Code :=
  .seq ((Bank.phase B.simulate).compile p) (.seq (B.start p)
    (.seq (.pair .input (.pair (B.trial p) (B.trial p))) B.combine))

end Parts

variable (S : FiatShamir.Sigma)

/-- A completed trial retains the challenge even if there was no response. -/
abbrev Trial := S.Challenge × Option S.Response

/-- A suspended computation may have already aborted. -/
def answer : S.Plan → S.Challenge → PMF (Option S.Response)
  | none, _ => PMF.pure none
  | some (_, k), c => k c

/-- The trial distribution including the abort branch. -/
def experiment (u : S.Plan) : PMF (Trial S) :=
  (uniform S.Challenge).bind fun c => (answer S u c).map (Prod.mk c)

/-- Interpret one trial as a Boolean observation. -/
def accept (x : S.Statement) (u : S.Plan) (r : Trial S) : Bool :=
  u.any fun a => r.2.any (S.check x a.1 r.1)

variable {W : Type} {R : S.Statement → W → Prop}

/-- Postprocess two trials using the assumed arithmetic primitive. -/
def finish (ss : S.SpecialSoundness R) (x : S.Statement) (u : S.Plan)
    (z : Trial S × Trial S) : Option W :=
  u.bind fun a => z.1.2.bind fun r => z.2.2.bind fun s =>
    ss.extract x a.1 z.1.1 r z.2.1 s

theorem observe_law (x : S.Statement) (u : S.Plan) :
    (experiment S u).bind (fun r => PMF.pure (accept S x u r)) = S.test x u := by
  rcases u with _ | ⟨a, k⟩ <;>
    simp [experiment, answer, accept, FiatShamir.Sigma.test, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, PMF.bind_const]

theorem solve_law (ss : S.SpecialSoundness R) (x : S.Statement) (u : S.Plan) :
    ((experiment S u).bind fun r => (experiment S u).map (Prod.mk r)).bind
      (fun z => PMF.pure (finish S ss x u z)) = S.pair ss x u := by
  rw [PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rcases u with _ | ⟨a, k⟩
  · simp [finish, FiatShamir.Sigma.pair, PMF.bind_const]
  · rfl

/-- A projection needed by the trial program, charged to its own clock. -/
theorem read_right (n : Nat) (x : Cell) {X : Type} (e : X → Cell) (y : X) :
    Run n (.snd .input) (.pair x (e y)) e (PMF.pure y) 0 := by
  apply Run.exact
  rw [PMF.pure_map]
  exact (Runs.ret _ _ 0).step.step

/-- The total error of the two compiled programs is a sum of local errors. -/
def startError (t : Nat) (ε : ℝ≥0∞) := ε + cost t ε
/-- One independent trial has the same number of phases as the first stage. -/
def trialError (t : Nat) (ε : ℝ≥0∞) := ε + cost t ε
/-- Accumulated observer error. -/
def observerError (t : Nat) (ε : ℝ≥0∞) := startError t ε + (trialError t ε + ε)
/-- Accumulated solver error. -/
def solverError (t : Nat) (ε : ℝ≥0∞) :=
  cost t ε + (startError t ε + ((trialError t ε + trialError t ε) + ε))

end
end SQIsign.Reduction
