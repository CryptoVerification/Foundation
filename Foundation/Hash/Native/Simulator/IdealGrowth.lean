module

public import Foundation.Hash.Native.Simulator.IdealStorage

/-!
# Bounds on tape growth in the ideal service

An extent bound at every transition, including malformed public
packets and every loading or rewinding state of the actual capability.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}
namespace Resources
open NativePacketComponent.Resources

private theorem pop_cells (t : Tape) : (pop t).cells ≤ t.cells := by
  simp only [pop, FixedWidthCopy.frontier, Tape.ofCells, Tape.cells, List.length_tail]
  omega

private theorem push_cells (b : Bool) (t : Tape) : (push b t).cells = t.cells + 1 := by
  simp [push, Tape.cells, Nat.add_assoc]

private theorem prefix_cells (b : Bool) (t : Tape) :
    ({ t with left := some b :: t.left } : Tape).cells = t.cells + 1 := by
  simp [Tape.cells]
  omega

private theorem reset_cells (t : Tape) :
    ({ t with left := [none] } : Tape).cells ≤ t.cells + 1 := by
  simp [Tape.cells]
  omega

private theorem drop_left (t : Tape) :
    ({ t with left := [] } : Tape).cells ≤ t.cells := by
  simp [Tape.cells]

private theorem only_left (t : Tape) :
    ({ left := t.left } : Tape).cells ≤ t.cells := by
  simp [Tape.cells]

private theorem seed_cells (dest : Destination) : (seed dest).cells ≤ 3 := by
  cases dest <;> decide

private theorem empty_cells : ({} : Tape).cells = 1 := rfl

private theorem run_extent (segment : Segment) (frame : Configuration State) :
    extent (.run segment frame) = frameSize (fun _ => 0) frame := by
  simp [extent, frameOf, remaining, pending, buffer]

private theorem validate_extent (frame : Configuration State) (raw stack : List Bool) (k : Nat) :
    extent (validateStep frame raw stack k) ≤ extent (.validate frame raw stack k) + 1 := by
  rcases frame with ⟨state, control, trace⟩
  unfold validateStep
  split
  · simp only [extent, frameOf, pending, remaining, buffer, List.length_cons]
    omega
  · cases control <;>
      simp only [extent, frameOf, pending, remaining, buffer, List.length_nil, NativeCode.frame,
        frameSize, ConfigurationEncoding.pc, ControllerExtent.frameExtent,
          ControllerExtent.controlExtent,
        Machine.ControllerExtent.machine, seed, Tape.cells, List.length_cons] <;> omega
  · simp only [extent, frameOf, pending, remaining, buffer, List.length_nil]
    omega

private theorem handoff_extent (segment : Segment) (frame : Configuration State) :
    extent (handoff segment frame) ≤ extent (.run segment frame) := by
  rcases frame with ⟨state, control, trace⟩
  cases control with
  | running machine =>
      have hpop := pop_cells machine.outputTape
      have hdrop := drop_left machine.inputTape
      have hleft := only_left machine.outputTape
      cases segment <;>
        simp only [handoff, emitStart] <;> try split
      all_goals
        simp only [extent, frameOf, pending, remaining, buffer, List.length_nil,
          NativeCode.frame, frameSize, ConfigurationEncoding.pc, ControllerExtent.frameExtent,
          ControllerExtent.controlExtent, Machine.ControllerExtent.machine, empty_cells]
        omega
  | _ => simp [handoff, extent, frameOf, pending, remaining, buffer]

private theorem move_extent (action : Action) (state : State) (trace : History)
    (input output : Tape) (raw stack : List Bool) :
    extent (moveStep n κ action state trace input output raw stack) ≤
      extent (.move action state trace input output raw stack) +
        (SimulatorLookup.headerPc n κ + 3) := by
  generalize hb : extent (.move action state trace input output raw stack) = b
  have hb' := le_of_eq hb
  clear hb
  simp only [extent, frameOf, pending, remaining, buffer, NativeCode.frame, frameSize,
    ConfigurationEncoding.pc, ControllerExtent.frameExtent, ControllerExtent.controlExtent,
    Machine.ControllerExtent.machine, max_le_iff] at hb'
  have hi := pop_cells input
  have ho := pop_cells output
  have hreset := reset_cells (pop input)
  have hl := input.cells_moveLeft_le
  have hr := output.cells_moveRight_le
  cases action <;> simp only [moveStep] <;> split
  all_goals try split
  all_goals try have hseed := seed_cells ‹Destination›
  all_goals try (unfold launch; split)
  all_goals try simp only [List.length_cons] at hb'
  all_goals
    simp only [extent, frameOf, pending, remaining, buffer, List.length_nil, List.length_cons,
      NativeCode.frame, frameSize, ConfigurationEncoding.pc, ControllerExtent.frameExtent,
      ControllerExtent.controlExtent, Machine.ControllerExtent.machine, empty_cells,
      push_cells, prefix_cells, max_le_iff]
    omega

theorem oracle_response (ideal : Ideal n κ State) (state : State) (request : List Bool)
    (answer : State × List Bool) (h : answer ∈ (bitOracle ideal state request).support) :
    answer.2.length ≤ n := by
  unfold bitOracle at h
  split at h
  · rw [PMF.mem_support_map_iff] at h
    obtain ⟨answer, _, rfl⟩ := h
    simp
  · rw [PMF.mem_support_pure_iff] at h
    subst answer
    simp

def growth (initial : Bits n) (terminal : Bits κ) :=
  addresses initial terminal + (n + κ + 1) + SimulatorLookup.headerPc n κ + 3

theorem step_extent (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (before after : Control State) (h : after ∈ (step initial terminal ideal before).support) :
    extent after ≤ extent before + growth initial terminal := by
  cases before with
  | start frame request =>
      rw [step, PMF.mem_support_pure_iff] at h
      subst after
      simp only [extent, frameOf, pending, remaining, buffer, List.length_nil, growth]
      omega
  | validate frame raw stack k =>
      rw [step, PMF.mem_support_pure_iff] at h
      subst after
      exact (validate_extent frame raw stack k).trans (by unfold growth; omega)
  | run segment frame =>
      rw [step] at h
      split at h
      · rw [PMF.mem_support_pure_iff] at h
        subst after
        exact (handoff_extent segment frame).trans (Nat.le_add_right _ _)
      · rw [PMF.mem_support_map_iff] at h
        obtain ⟨result, hr, rfl⟩ := h
        have hframe := NativePacketComponent.Resources.frame_step (fun _ => 0)
          (image initial terminal segment) (bitOracle ideal) 0 n
          (fun s q a ha => ⟨le_rfl, oracle_response ideal s q a ha⟩) frame result hr
        have hp := address_le initial terminal segment
        rw [run_extent, run_extent, growth]
        unfold NativePacketComponent.Resources.increment at hframe
        omega
  | move action state trace input output raw stack =>
      rw [step, PMF.mem_support_pure_iff] at h
      subst after
      exact (move_extent (n := n) (κ := κ) action state trace input output raw stack).trans
        (by unfold growth; omega)
  | returned frame packet =>
      rw [step, PMF.mem_support_pure_iff] at h
      subst after
      exact Nat.le_add_right _ _

theorem eval_extent (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (elapsed : Nat) (before after : Control State)
    (h : after ∈ (TimedExecution.eval (step initial terminal ideal) elapsed before).support) :
    extent after ≤ extent before + elapsed * growth initial terminal := by
  induction elapsed generalizing before with
  | zero =>
      rw [TimedExecution.eval, PMF.mem_support_pure_iff] at h
      subst after
      simp
  | succ elapsed ih =>
      rw [TimedExecution.eval, PMF.mem_support_bind_iff] at h
      obtain ⟨middle, hm, ha⟩ := h
      have h₁ := step_extent initial terminal ideal before middle hm
      have h₂ := ih middle ha
      rw [Nat.add_mul, Nat.one_mul]
      omega

end Resources
end Foundation.Hash.Native.SimulatorIdealService
