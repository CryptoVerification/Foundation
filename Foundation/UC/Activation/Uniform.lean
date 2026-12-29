module

public import Foundation.UC.Activation.Separation

/-!
# Why per-parameter simulators cannot simply be made uniform

A world may expose an arbitrary sequence of one-bit laws at its network port. An
unrestricted simulator can sample the specified law at each parameter. No countable
list of simulator families works for every such system, even for a fixed observer.
-/

@[expose] public section

namespace UC.Activation

open Foundation.Probability

/-- Return a fresh sample on every network request. -/
noncomputable def source (μ : PMF Bool) : World output output where
  State := Unit
  init := PMF.pure ()
  honest _ _ := PMF.pure (false, ())
  adversary _ _ := μ.map (·, ())

/-- Simulate the network locally using a law chosen before the environment. -/
noncomputable def emit (μ : PMF Bool) : Converter output output where
  State := Unit
  init := PMF.pure ()
  act _ _ := .draw μ fun b => .done (b, ())

/-- Request just one bit through the adversarial interface. -/
def poll : Environment output output := .ask (.inr ()) .done

theorem poll_source (μ : PMF Bool) : (source μ).exec poll = μ := by
  simp only [World.exec, source, poll, World.handler, route, Script.run, PMF.pure_bind]
  erw [PMF.bind_map, PMF.map_bind]
  change (μ.bind fun b => (PMF.pure (b, ())).map Prod.fst) = μ
  simp only [PMF.pure_map]
  exact PMF.bind_pure _

theorem simulate_source (μ : PMF Bool) : Simulates (source μ) (signal false) (emit μ) 0 := by
  apply (World.Near.refl _).congr
  apply World.exec_eq (W := source μ) (V := (signal false).plug (emit μ)) (fun _ => ((), ()))
  · simp only [source, World.plug, signal, emit, joint, PMF.pure_bind, PMF.pure_map]
  · intro q s
    simp only [source, World.plug, signal, emit, onLeft, PMF.pure_map]
    rfl
  · intro q s
    simp only [source, World.plug, signal, emit, install, Script.run, PMF.map_bind,
      PMF.map_comp, PMF.pure_map]
    rfl

/-- Even perfect pointwise emulation does not imply simulation by a member of an arbitrary
fixed finite-description model. The real family may itself have no uniform implementation. -/
theorem statistical_not_uniform {C : Type} [Encodable C]
    (machine : C → Nat → Converter output output) :
    ∃ R : Family (fun _ => output) (fun _ => output),
      (∀ n, Realizes (R n) (signal false) 0) ∧
      ∀ c, ¬ Negligible (fun n => probabilityGap
        (((R n).plug (.copy output)).accept poll)
        (((signal false).plug (machine c n)).accept poll)) := by
  obtain ⟨W, hw⟩ := no_uniform_translation
    (fun c n => ((signal false).plug (machine c n)).exec poll)
  refine ⟨fun n => source ((W n).exec read), fun n => (simulate_source _).realizes, ?_⟩
  intro c
  simpa only [World.accept, World.exec_copy, poll_source] using hw c

end UC.Activation
