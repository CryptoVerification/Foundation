module

public import Foundation.Hash.Native.Simulator.UniformRebuild

/-!
# Stopped execution of the uniform simulator

Physical stopped execution for the single width-independent controller.
The horizon is a proof bound. The controller reads only bit stacks, immutable
row cursors, and an external raw-packet capability. The typed observation
is applied after stopping and does not guide any step.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (table : Table n κ) (state : State)

/-- First return with the exact saved stacks, private state and call trace. -/
noncomputable def uniformStopped (prior : History) (raw : List Bool) :
    PMF (Stack.Runtime State × Nat) :=
  runToBoundary (Stack.tick (bitOracle ideal)) Stack.boundary (uniformTime n κ table.length)
    (Stack.begin initial.toList terminal.toList (Stack.rows table) state prior raw)

theorem uniformStopped_eq (prior : History) (query : Key n κ) :
    (uniformStopped initial terminal ideal table state prior (rawQuery query)).map Prod.fst =
      (compressionLaw initial terminal ideal table state query).map (Stack.encodeFinal prior) := by
  let P := TimedExecution.Procedure.ofFixed (Stack.tick (bitOracle ideal))
    (fun _ : Unit => Stack.begin initial.toList terminal.toList (Stack.rows table) state prior
      (rawQuery query))
    (fun _ => Stack.encodeFinal prior) (fun _ =>
      compressionLaw initial terminal ideal table state query)
    (fun _ => uniformTime n κ table.length)
    (fun _ => Stack.typed_settles initial terminal ideal state prior table query _ le_rfl)
  exact P.stopped_frames () Stack.boundary (fun _ _ => rfl) (Stack.absorbing (bitOracle ideal))

/-- This interface observes only the calls made during this round. -/
noncomputable def uniformCompressionCosted (raw : List Bool) : PMF (Reply n κ State × Nat) :=
  (uniformStopped initial terminal ideal table state [] raw).map
    (fun out => (Stack.observe n κ [] out.1, out.2))

theorem uniformCompressionCosted_eq (query : Key n κ) :
    (uniformCompressionCosted initial terminal ideal table state (rawQuery query)).map Prod.fst =
      compressionLaw initial terminal ideal table state query := by
  have h := congrArg (PMF.map (Stack.observe n κ []))
    (uniformStopped_eq initial terminal ideal table state [] query)
  simp only [PMF.map_comp, Function.comp_def, Stack.observe_final] at h
  change _ = (compressionLaw initial terminal ideal table state query).map id at h
  rw [PMF.map_id] at h
  simpa only [uniformCompressionCosted, PMF.map_comp, Function.comp_def] using h

theorem uniformCompression_bound (query : Key n κ) (out : Reply n κ State × Nat)
    (h : out ∈ (uniformCompressionCosted initial terminal ideal table state
        (rawQuery query)).support) :
    out.2 ≤ uniformTime n κ table.length := by
  rw [uniformCompressionCosted, PMF.mem_support_map_iff] at h
  obtain ⟨frame, hs, he⟩ := h
  subst out
  exact runToBoundary_bounded _ _ _ _ frame hs

end Foundation.Hash.Native.SimulatorUniform
