module

public import Foundation.UC.Activation.Machine
public import Foundation.UC.Restricted

/-!
# Equivalence for terminating, synchronous activations

A write by the environment addresses the honest machine or the adversary. While the
environment is suspended, the adversary may perform repeated network writes. Its private
register persists between activations. The driver never invokes the script interpreter.
-/

@[expose] public section

namespace UC.Activation

open Foundation.Probability
open scoped ENNReal

/-- A persistent interactive machine activated by a message on its external interface. -/
structure Actor (A B : Port) where
  /-- Memory retained between activations. -/
  State : Type
  /-- Private initial state. -/
  init : PMF State
  /-- Start a computation after receiving a message. -/
  activate : ∀ q : B.Request, State → Machine A (B.Reply q × State)

variable {H A B P : Port}

/-- Expose the actor to the script semantics. -/
noncomputable def Actor.compile (a : Actor A P) : Converter A P :=
  ⟨a.State, a.init, fun q s => (a.activate q s).script⟩

/-- Turn a converter into a machine retaining exactly its private register. -/
def Actor.ofConverter (a : Converter A P) : Actor A P :=
  ⟨a.State, a.init, fun q s => Machine.ofScript (a.act q s)⟩

@[simp] theorem Actor.roundtrip (a : Converter A P) : (ofConverter a).compile = a := by
  simp only [compile, ofConverter, Machine.script_ofScript]

/-- Deliver an activation, keeping all state updates of the receiver. -/
noncomputable def dispatch (W : World H A) (a : Actor A P) :
    Handler (H ⊞ P) (W.State × a.State)
  | .inl q, s => (W.honest q s.1).map (fun r => (r.1, r.2, s.2))
  | .inr q, s =>
    let M := a.activate q s.2
    (M.drive W.adversary M.start s.1).map fun r => (r.1.1, r.2, r.1.2)

/-- An interactive environment with a final output bit. -/
abbrev Observer (H P : Port) := Machine (H ⊞ P) Bool

/-- Direct experiment, with independent startup and alternating control transfer. -/
noncomputable def exec (W : World H A) (a : Actor A P) (Z : Observer H P) : PMF Bool :=
  W.init.bind fun w => a.init.bind fun t =>
    (Z.drive (dispatch W a) Z.start (w, t)).map Prod.fst

theorem exec_eq (W : World H A) (a : Actor A P) (Z : Observer H P) :
    exec W a Z = (W.plug a.compile).exec Z.script := by
  have he : dispatch W a = (W.plug a.compile).handler := by
    funext q s
    cases q with
    | inl => rfl
    | inr =>
      simp only [dispatch, Machine.drive_eq]
      rfl
  unfold exec World.exec
  rw [← he]
  simp only [Machine.drive_eq, Machine.script, World.plug, Actor.compile, joint, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]

/-- Simulation quantified over machine actors and observers in the activation model. -/
def Emulates (R : World H A) (F : World H B) (ε : ℝ≥0∞) : Prop :=
  ∀ ⦃P : Port⦄ (a : Actor A P), ∃ s : Actor B P,
    ∀ Z : Observer H P, probabilityGap (winProb (exec R a Z)) (winProb (exec F s Z)) ≤ ε

theorem emulates_iff {R : World H A} {F : World H B} {ε : ℝ≥0∞} :
    Emulates R F ε ↔ Realizes R F ε := by
  constructor
  · intro h P a
    obtain ⟨s, hs⟩ := h (Actor.ofConverter a)
    refine ⟨s.compile, fun Z => ?_⟩
    simpa only [exec_eq, Actor.roundtrip, Machine.script_ofScript, World.accept]
      using hs (Machine.ofScript Z)
  · intro h P a
    obtain ⟨s, hs⟩ := h a.compile
    refine ⟨Actor.ofConverter s, fun Z => ?_⟩
    rw [exec_eq, exec_eq, Actor.roundtrip]
    exact hs Z.script

/-- Restricted emulation with a single actor family fixed before the observer family.
Admissibility is checked on the compiled families. -/
def EmulatesIn {H A B : Nat → Port} (π : Policy) (R : Family H A) (F : Family H B) : Prop :=
  ∀ ⦃P : Nat → Port⦄ (a : ∀ n, Actor (A n) (P n)), π.agent (fun n => (a n).compile) →
    ∃ s : ∀ n, Actor (B n) (P n), π.agent (fun n => (s n).compile) ∧
      ∀ Z : ∀ n, Observer (H n) (P n), π.test (fun n => (Z n).script) →
        Negligible (fun n =>
          probabilityGap (winProb (exec (R n) (a n) (Z n))) (winProb (exec (F n) (s n) (Z n))))

theorem emulatesIn_iff {H A B : Nat → Port} {π : Policy} {R : Family H A} {F : Family H B} :
    EmulatesIn π R F ↔ RealizesIn π R F := by
  constructor
  · intro h P a ha
    obtain ⟨s, hs, g⟩ := h (P := P) (fun n => Actor.ofConverter (a n)) (by simpa only
      [Actor.roundtrip] using ha)
    refine ⟨_, hs, fun Z hz => ?_⟩
    simpa only [exec_eq, Actor.roundtrip, Machine.script_ofScript, World.accept]
      using g (fun n => Machine.ofScript (Z n)) (by simpa only [Machine.script_ofScript] using hz)
  · intro h P a ha
    obtain ⟨s, hs, g⟩ := h _ ha
    refine ⟨fun n => Actor.ofConverter (s n), by simpa only [Actor.roundtrip] using hs, ?_⟩
    intro Z hz
    simp only [exec_eq, Actor.roundtrip]
    exact g _ hz

end UC.Activation
