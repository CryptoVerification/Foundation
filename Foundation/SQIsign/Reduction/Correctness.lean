module

public import Foundation.SQIsign.Reduction.Compiler

/-!
# Local certificates imply the exact target semantics up to sampler errors

No plan (which contains a mathematical function) is encoded into a cell.
Only a reachable machine frame needs to be stored. Its denotation relates
the state representation to the generic proof.
-/

@[expose] public section

namespace SQIsign.Reduction

open CHK.PPT Foundation.Probability FiatShamir
open scoped ENNReal
noncomputable section

variable {S : FiatShamir.Sigma} {M W H : Type} {R : S.Statement → W → Prop}

/-- A public key and a fixed number of samples. -/
abbrev Batch (S : FiatShamir.Sigma) (X : Type) (t : Nat) :=
  {z : S.Statement × List X // z.2.length = t}

/-- The interface between the compiler and backend operations at one parameter.
Neither complete reduction program occurs in the obligations. -/
structure Backend (B : Parts) (p : Code) (n : Nat) (ε : ℝ≥0∞)
    (A : S.Statement → S.Forger M) (ss : S.SpecialSoundness R) (sim : S.Simulator H)
    (view : S.View → Cell) (hints : S.Statement × List H → Cell)
    (witness : Option W → Cell) where
  /-- Reachable suspended computations. -/
  Frame : Type
  /-- The saved key and semantics of the suspended execution. -/
  denote : Frame → S.Statement × S.Plan
  /-- Physical register layouts. -/
  frame : Frame → Cell
  /-- Position encoding. -/
  slot : Fin (p.time n + 1) → Cell
  /-- Challenge encoding. -/
  challenge : S.Challenge → Cell
  /-- Optional answer encoding. -/
  response : Option S.Response → Cell
  /-- Ideal state obtained at the selected source position. -/
  freeze : S.View × Fin (p.time n + 1) → PMF Frame
  /-- Save a frame instead of an arbitrary host continuation. -/
  frozen : ∀ v i, (freeze (v, i)).map denote =
    (S.pick v.1 (A v.1) [] [] v.2 i.val).map (Prod.mk v.1)
  /-- Uniform position up to the local sampler error. -/
  choose : ∀ v : S.View,
    Run n B.choose (view v) slot (uniform (Fin (p.time n + 1))) ε
  /-- Start at the public key and stop at the selected hash position. -/
  suspend : B.suspend.Spec p n (fun z => .pair (view z.1) (slot z.2)) frame freeze ε
  /-- One fresh challenge for each invocation. -/
  coins : ∀ s, Run n B.challenge (frame s) challenge (uniform S.Challenge) ε
  /-- Resume the saved state with an external challenge. -/
  resume : B.resume.Spec p n (fun z : Frame × S.Challenge =>
    .pair (frame z.1) (challenge z.2)) response (fun z => answer S (denote z.1).2 z.2) ε
  /-- Verification on the saved commitment. -/
  check : ∀ s r, Run n B.check
    (.pair (frame s) (.pair (challenge r.1) (response r.2))) PPT.bit
    (PMF.pure (accept S (denote s).1 (denote s).2 r)) ε
  /-- The assumed two-opening arithmetic including the abort case. -/
  combine : ∀ s (z : Trial S × Trial S), Run n B.combine
    (.pair (frame s) (.pair (.pair (challenge z.1.1) (response z.1.2))
      (.pair (challenge z.2.1) (response z.2.2)))) witness
    (PMF.pure (finish S ss (denote s).1 (denote s).2 z)) ε
  /-- Shared representation of public keys. -/
  key : S.Statement → Cell
  /-- A single hint. -/
  hint : H → Cell
  /-- A single transcript. -/
  transcript : S.Transcript → Cell
  /-- Input stack layout. -/
  input : ∀ x hs, hints (x, hs) = .pair (key x) (stack hint hs.reverse)
  /-- Output stack layout. -/
  output : ∀ x ts, view (x, ts) = .pair (key x) (stack transcript ts)
  /-- Simulate one transcript. Iteration is supplied by the compiler. -/
  simulate : ∀ x h, Run n B.simulate (.pair (key x) (hint h)) transcript (sim x h) ε

namespace Backend

variable {B : Parts} {p : Code} {n : Nat} {ε : ℝ≥0∞} {A : S.Statement → S.Forger M}
    {ss : S.SpecialSoundness R} {sim : S.Simulator H}
    {view : S.View → Cell} {hints : S.Statement × List H → Cell} {witness : Option W → Cell}
    (D : Backend B p n ε A ss sim view hints witness)

/-- Distribution of a single saved configuration. -/
def saved (v : S.View) : PMF D.Frame :=
  (uniform (Fin (p.time n + 1))).bind fun i => D.freeze (v, i)

theorem start (v : S.View) :
    Run n (B.start p) (view v) D.frame (D.saved v) (startError (p.time n) ε) :=
  (D.choose v).keep.seq (f := fun i => D.freeze (v, i)) fun i => D.suspend.run (v, i)

theorem saved_law (v : S.View) :
    (D.saved v).map D.denote = (S.passive A (p.time n) v).map (Prod.mk v.1) := by
  simp only [saved, FiatShamir.Sigma.passive, PMF.map_bind, D.frozen]

theorem trial (s : D.Frame) :
    Run n (B.trial p) (D.frame s) (fun z : Trial S =>
      .pair (D.challenge z.1) (D.response z.2))
      (experiment S (D.denote s).2) (trialError (p.time n) ε) := by
  unfold Parts.trial experiment trialError
  apply (D.coins s).keep.seq
  intro c
  have h := (read_right n (D.frame s) D.challenge c).pair (D.resume.run (s, c))
  rwa [PMF.pure_bind, zero_add] at h

include D in
theorem observer (v : S.View) :
    Run n (B.observer p) (view v) PPT.bit (S.observer A (p.time n) v)
      (observerError (p.time n) ε) := by
  have tail (s : D.Frame) := (D.trial s).keep.seq (f := fun r =>
    PMF.pure (accept S (D.denote s).1 (D.denote s).2 r)) (D.check s)
  simp only [observe_law] at tail
  have r := (D.start v).seq (f := fun s => S.test (D.denote s).1 (D.denote s).2) tail
  have e := congrArg (fun law => law.bind (fun z => S.test z.1 z.2)) (D.saved_law v)
  simp only [PMF.bind_map, Function.comp_def] at e
  rw [e] at r
  exact r

include D in
theorem solver (u : Batch S H (p.time n)) :
    Run n (B.solver p) (hints u.val) witness (S.solver ss sim A (p.time n) u.val.1 u.val.2)
      (solverError (p.time n) ε) := by
  have tail (s : D.Frame) := ((D.trial s).pair (D.trial s)).keep.seq
    (f := fun z => PMF.pure (finish S ss (D.denote s).1 (D.denote s).2 z)) (D.combine s)
  simp only [solve_law] at tail
  let g (v : S.View) := (S.passive A (p.time n) v).bind (S.pair ss v.1)
  have next (v : S.View) :
      Run n (.seq (B.start p)
        (.seq (.pair .input (.pair (B.trial p) (B.trial p))) B.combine))
        (view v) witness (g v)
        (startError (p.time n) ε + ((trialError (p.time n) ε + trialError (p.time n) ε) + ε)) :=
    by
      have r := (D.start v).seq (f := fun s => S.pair ss (D.denote s).1 (D.denote s).2) tail
      have e := congrArg (fun law => law.bind (fun z => S.pair ss z.1 z.2)) (D.saved_law v)
      simp only [PMF.bind_map, Function.comp_def] at e
      rw [e] at r
      exact r
  have bank : Run n ((Bank.phase B.simulate).compile p) (hints u.val)
      (fun ts => view (u.val.1, ts)) (S.simulateList sim u.val.1 u.val.2)
      (cost (p.time n) ε) := by
    simp_rw [D.output]
    rw [show hints u.val = _ from D.input u.val.1 u.val.2]
    exact Bank.run p B.simulate sim u.val.1 (D.key u.val.1) D.hint D.transcript
      u.val.2 u.property (D.simulate u.val.1)
  exact bank.seq (f := fun ts => g (u.val.1, ts)) fun ts => next (u.val.1, ts)

end Backend
end
end SQIsign.Reduction
