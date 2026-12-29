module

public import Foundation.CHK.PPT

/-!
# Executable CHK proof checks

A singleton test fixture lets us exercise all component contracts, both handlers, and
the generated branches without postulating security of any primitive. It is only a test
of execution and does not serve as a cryptographic instantiation.
-/

@[expose] public section

namespace CHKPPTExamples

open CHK.PPT Foundation.Probability

/-- The fixture has a single key, message and signature. -/
noncomputable abbrev sig : SignatureScheme ProbComp where
  PublicKey := Unit
  SecretKey := Unit
  Message := Unit
  Signature := Unit
  keygen := PMF.pure ((), ())
  sign _ _ := PMF.pure ()
  verify _ _ _ := true

/-- Singleton IBE with deterministic local routines. -/
noncomputable abbrev ibe : IBE sig.PublicKey sig.Message where
  PublicKey := Unit
  MasterKey := Unit
  PrivateKey := Unit
  Message := Unit
  setup := PMF.pure ((), ())
  extract _ _ := ()
  encrypt _ _ _ := PMF.pure ()
  decrypt _ _ := some ()

/-- A unit value occupies one empty register. -/
def unit : Unit ↪ Cell := ⟨fun _ => .nil, fun _ _ _ => rfl⟩

/-- All atomic fields use the unit encoding. -/
noncomputable def layout : Layout sig ibe :=
  ⟨unit, unit, unit, unit, unit, unit, unit, unit⟩

/-- The freshness test checks for absence of a prior pair. -/
def routines : Library where
  keygen := .pair .nil .nil
  sign := .nil
  verify := .pair .nil .nil
  same := .pair .nil .nil
  fresh := .branch (.fst .input) .nil (.pair .nil .nil)
  setup := .pair .nil .nil
  extract := .pair .nil .nil
  decrypt := .fst .input
  encrypt := .nil

theorem routines_run (n : Nat) : ImplementsLibrary routines layout n 6 where
  keygen := by
    rw [show sig.keygen = PMF.pure ((), ()) from rfl, PMF.pure_map]
    exact (Runs.ret closed _ 3).step.step.step
  sign := by
    intro sk c
    change Runs _ _ _ ((PMF.pure ()).map _)
    rw [PMF.pure_map]
    exact (Runs.ret closed _ 5).step
  verify := fun _ => (Runs.ret closed _ 3).step.step.step
  same := by
    rintro ⟨⟩ ⟨⟩
    simp only [decide_true]
    exact (Runs.ret closed _ 3).step.step.step
  fresh := by
    rintro (_ | ⟨⟨⟩, ⟨⟩⟩) ⟨⟨⟩, ⟨⟩⟩ <;> simp
    · exact (Runs.ret closed _ 0).step.step.step.step.step.step
    · exact (Runs.ret closed _ 2).step.step.step.step
  setup := by
    rw [show ibe.setup = PMF.pure ((), ()) from rfl, PMF.pure_map]
    exact (Runs.ret closed _ 3).step.step.step
  extract := fun _ _ => (Runs.ret closed _ 3).step.step.step
  decrypt := by
    rintro (_ | k) _ <;> exact (Runs.ret closed _ 4).step.step
  encrypt := by
    intro pk vk m
    change Runs _ _ _ ((PMF.pure ()).map _)
    rw [PMF.pure_map]
    exact (Runs.ret closed _ 5).step

/-- One program library at all security parameters. -/
noncomputable def suite : Suite where
  S _ := sig
  I _ := ibe
  layout _ := layout
  library := routines
  cost := ⟨fun _ => 6, .const 6⟩
  implements := routines_run

/-- Choose two unit messages, replay once, and use a fair coin for the guess. -/
def replay : Stages :=
  (.pair .nil (.pair .nil .nil), .seq (.snd .input) (.seq .ask .coin))

theorem replay_legal (n : Nat) : WellFormed layout replay n 6 := by
  refine ⟨fun s => s = .nil, ?_, ?_⟩
  · intro pk
    exact ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _,
      ((), (), ⟨.nil, rfl⟩), rfl⟩
  · intro s _ ct
    exact ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _,
      ⟨ct, rfl⟩, fun _ => ⟨Nat.succ_pos _, fun b => ⟨b, rfl⟩⟩⟩

theorem admitted : suite.Admits replay :=
  suite.admits_iff.mpr fun n => ⟨6, replay_legal n⟩

-- Nested counted loops have a quadratic bound even when the input is large.
example (n : Nat) (x : Cell) :
    Trace.Depth ((Code.loop (.loop .input)).run n x) (n * (n * 2 + 1 + 1) + 1) :=
  Code.depth _ n x

example : ∃ A : suite.Attack, ∃ T : Clock,
    suite.ExtractionRuns (CHK.ibeFamily suite.S suite.I A) (compileIBE routines replay)
      (T.compile suite.cost) ∧
    suite.SigningRuns (CHK.signatureFamily suite.S suite.I A) (compileSignature routines replay)
      (T.compile suite.cost) := by
  choose A h using fun n => (replay_legal n).reify
  let t : Clock := ⟨fun _ => 6, .const 6⟩
  have src : suite.SourceRuns A replay t := h
  exact ⟨A, t, src.extraction, src.signing⟩

/-- Submit the only valid pair before the challenge. -/
def early : Stages := (.seq replay.1 (.seq .ask replay.1), .nil)

private def deterministic : Trace → Option Cell
  | .ret x => some x
  | .step p => deterministic p
  | _ => none

-- Stop at the first valid pair before requesting a signature.
example : deterministic ((compileSignature routines early).1.run 7 .nil) =
  some (.stop (.pair .nil .nil)) := rfl

-- An identical signed challenge after issuance is never a fresh pair.
example : deterministic ((compileSignature routines (replay.1, .seq (.snd .input) .ask)).2.run 7
  (.pair (.pair .nil (.pair .nil (.pair .nil .nil))) .nil)) = some .nil := rfl

/-- A missing call budget is rejected even for a deterministic replay. -/
example : ¬ WellFormed layout replay 0 4 := by
  rintro ⟨valid, h, k⟩
  obtain ⟨c, hc⟩ := (h ()).2.2.2.2.2
  have hbad := (k _ c.2.2.property ((), (), ())).2.2.2.2.1
  exact Nat.lt_irrefl 0 hbad

example (D : Suite) (P : Stages) (hP : D.Admits P)
    (hi : SecureOnWithin (CHK.selective D.S) D.ibe D.I)
    (hs : SecureOnWithin OneTime.strong D.ots D.S) :
    Negligible (fun n => guessingAdvantage (winProb (game (D.layout n) P n))) :=
  D.secure_code hi hs hP

end CHKPPTExamples
