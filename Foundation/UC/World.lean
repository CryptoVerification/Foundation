module

public import Foundation.UC.Interaction

/-!
# Interactive worlds and their observations

An environment schedules both ports. The honest and adversarial interfaces may read and
update the same hidden state. Only the environment's final bit leaves the experiment.
-/

@[expose] public section

namespace UC

open Foundation.Probability
open scoped ENNReal

/-- A real protocol or ideal functionality with two distinct interfaces. -/
structure World (H A : Port) where
  /-- Hidden state shared by the two ports. -/
  State : Type
  /-- Initial state sampled once per experiment. -/
  init : PMF State
  /-- Activations by honest clients. -/
  honest : Handler H State
  /-- Activations by the network or adversary. -/
  adversary : Handler A State

/-- An adaptive scheduler and distinguisher with private randomness. -/
abbrev Environment (H A : Port) := Script (H ⊞ A) Bool

variable {H A B K : Port} {S T X : Type}

/-- Independent initialization of two memories. -/
noncomputable def joint (μ : PMF S) (ν : PMF T) : PMF (S × T) :=
  μ.bind fun s => ν.map (s, ·)

/-- Preserve the left memory across an operation on the right one. -/
noncomputable def onRight (h : Handler A T) : Handler A (S × T) :=
  fun q st => (h q st.2).map fun r => (r.1, st.1, r.2)

/-- Preserve the right memory across an operation on the left one. -/
noncomputable def onLeft (h : Handler A S) : Handler A (S × T) :=
  fun q st => (h q st.1).map fun r => (r.1, r.2, st.2)

namespace World

variable (W : World H A)

/-- Dispatch calls according to the environment's chosen port. -/
def handler := route W.honest W.adversary

/-- Hide all internal memory at the end of the interaction. -/
noncomputable def exec (Z : Environment H A) : PMF Bool :=
  W.init.bind fun s => (Z.run W.handler s).map Prod.fst

/-- Acceptance probability of an environment. -/
noncomputable def accept (Z : Environment H A) := winProb (W.exec Z)

/-- A single error bound uniform over all interactive tests. -/
def Near (V : World H A) (ε : ℝ≥0∞) : Prop :=
  ∀ Z, probabilityGap (W.accept Z) (V.accept Z) ≤ ε

variable {W} {V U : World H A} {ε δ : ℝ≥0∞}

theorem Near.refl (W : World H A) : W.Near W 0 := by
  intro Z
  simp

theorem Near.trans (p : W.Near V ε) (q : V.Near U δ) : W.Near U (ε + δ) :=
  fun Z => (probabilityGap.triangle _ (V.accept Z) _).trans (add_le_add (p Z) (q Z))

theorem Near.congr (p : W.Near V ε) (e : ∀ Z, V.exec Z = U.exec Z) : W.Near U ε := by
  intro Z
  unfold accept
  rw [← e]
  exact p Z

/-- A state abstraction that commutes with both transitions preserves all observations. -/
theorem exec_eq (f : W.State → V.State) (init : W.init.map f = V.init)
    (honest : ∀ q s, (W.honest q s).map (Prod.map id f) = V.honest q (f s))
    (adv : ∀ q s, (W.adversary q s).map (Prod.map id f) = V.adversary q (f s))
    (Z : Environment H A) : W.exec Z = V.exec Z := by
  have step : ∀ q s, (W.handler q s).map (Prod.map id f) = V.handler q (f s) := by
    rintro (q | q) s
    · exact honest q s
    · exact adv q s
  unfold exec
  rw [← init, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext s
  simp only [Function.comp_apply]
  induction Z generalizing s with
  | done => simp only [Script.run, PMF.pure_map]
  | draw _ _ ih => simp only [Script.run, PMF.map_bind, ih]
  | ask q _ ih =>
    rw [Script.run, Script.run, ← step, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)

/-- Extend both interfaces by one stateful service that may call either internal port. -/
noncomputable def extend (W : World H A) (μ : PMF T)
    (a : Service (H ⊞ A) (K ⊞ B) T) : World K B where
  State := W.State × T
  init := joint W.init μ
  honest q := install W.handler a (.inl q)
  adversary q := install W.handler a (.inr q)

/-- Run all extra state and scheduling logic locally inside the environment. -/
def pull (μ : PMF T) (a : Service (H ⊞ A) (K ⊞ B) T) (Z : Environment K B) :
    Environment H A :=
  .draw μ fun t => (Z.inline a t).bind fun x => .done x.1

theorem exec_extend (W : World H A) (μ : PMF T) (a : Service (H ⊞ A) (K ⊞ B) T)
    (Z : Environment K B) : (W.extend μ a).exec Z = W.exec (pull μ a Z) := by
  have h : (W.extend μ a).handler = install W.handler a := by
    funext q
    cases q <;> rfl
  unfold exec
  rw [h]
  simp only [extend, joint, PMF.bind_bind, PMF.bind_map, pull, Script.run,
    Script.run_bind, Script.run_inline, PMF.map_bind, PMF.pure_map, Function.comp_def]
  rfl

/-- Contextual closure for arbitrary well-founded stateful services. -/
theorem Near.extend (p : W.Near V ε) (μ : PMF T) (a : Service (H ⊞ A) (K ⊞ B) T) :
    (W.extend μ a).Near (V.extend μ a) ε := by
  intro Z
  unfold accept
  rw [exec_extend, exec_extend]
  exact p _

end World
end UC
