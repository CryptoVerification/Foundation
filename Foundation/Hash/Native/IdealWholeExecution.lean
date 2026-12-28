module

public import Foundation.Hash.Native.Simulator.UniformReply

/-!
# A native machine for the two ideal interfaces

A concrete two-window machine. Both routes retain the same table tape
and invoke the same stateful ideal service. The low route runs the complete
compression simulator. The high route writes its actual raw message,
executes a native call, and reads the resulting output.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}

abbrev Request (n κ : Nat) := WorldInput (Bits κ) (Bits n)

def packet : Request n κ → List Bool
  | .inl blocks => false :: hashRequest blocks
  | .inr key => true :: rawQuery key

def directReply (table : Table n κ) (blocks : List (Bits κ)) (answer : State × Bits n) :
    Reply n κ State := ⟨table, answer.1, [(blocks, answer.2)], answer.2⟩

noncomputable def worldLaw (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (table : Table n κ) (state : State) : Request n κ → PMF (Reply n κ State)
  | .inl blocks => (ideal state blocks).map (directReply table blocks)
  | .inr key => compressionLaw initial terminal ideal table state key

theorem worldLaw_projection (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (table : Table n κ) (state : State) (q : Request n κ) :
    (worldLaw initial terminal ideal table state q).map
      (fun reply => ((reply.table, reply.state), reply.value)) =
      idealWorld ideal initial terminal (table, state) q := by
  cases q with
  | inl blocks => rw [worldLaw, PMF.map_comp]; rfl
  | inr key => exact compression_projection initial terminal ideal table state key

inductive Window (State : Type)
  | start (frame : Configuration State) (request : List Bool)
  | component (body : SimulatorIdealService.Control State)
  | prepare (state : State) (trace : History) (input : Tape) (pending reversed : List Bool)
  | write (state : State) (trace : History) (input output : Tape) (pending : List Bool)
  | calling (frame : Configuration State)

def Window.ready : Window State → Option (Configuration State × List Bool)
  | .component c => SimulatorIdealService.ready c
  | _ => none

def Window.boundary (w : Window State) := w.ready.isSome

def Window.exit (out : Configuration State × List Bool) : Window State := .component (asControl out)

noncomputable def Window.step (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State) :
    Window State → PMF (Window State)
  | .start frame (true :: rest) => PMF.pure (.component (beginRound frame rest))
  | .start frame (false :: rest) =>
      match frame.control with
      | .running m => PMF.pure (.prepare frame.state frame.reverseTrace m.inputTape rest [])
      | _ => PMF.pure (.exit (frame, []))
  | .start frame [] => PMF.pure (.exit (frame, []))
  | .component c => (SimulatorIdealService.step initial terminal ideal c).map .component
  | .prepare state trace input (bit :: rest) acc =>
      PMF.pure (.prepare state trace input rest (bit :: acc))
  | .prepare state trace input [] acc =>
      PMF.pure (.write state trace input {} acc)
  | .write state trace input output (bit :: rest) =>
      PMF.pure (.write state trace input (push bit output) rest)
  | .write state trace input output [] =>
      PMF.pure (.calling (NativeCode.frame state trace {inputTape := input, outputTape := output}))
  | .calling frame =>
      if Reification.terminal frame.control then
        match frame.control with
        | .running m => PMF.pure (.component (emitStart frame.state frame.reverseTrace
            m.inputTape m.outputTape))
        | _ => PMF.pure (.exit (frame, []))
      else (Reification.timedStep hashProgram (bitOracle ideal) frame).map .calling

def directLimit (n len : Nat) :=
  (2 * len + 2) + ((2 * len + 3 * n + 7) + (2 * n + 2 + 1))

def windowLimit (n κ count : Nat) : List Bool → Nat
  | false :: raw => directLimit n raw.length + 1
  | true :: _ => roundLimit n κ count + 1
  | [] => 1

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
local notation "wstep" => Window.step initial terminal ideal

theorem Window.absorbs (w : Window State) (h : w.boundary = true) :
    (wstep) w = PMF.pure w := by
  cases w with
  | component c =>
      rw [Window.step, SimulatorIdealService.absorbing initial terminal ideal c h, PMF.pure_map]
  | _ => cases h

theorem Window.component_run (c : SimulatorIdealService.Control State) (fuel : Nat) :
    TimedExecution.eval wstep fuel (.component c) =
      (TimedExecution.eval (SimulatorIdealService.step initial terminal ideal)
        fuel c).map .component :=
  (eval_map (SimulatorIdealService.step initial terminal ideal) wstep Window.component
    (fun _ => rfl) fuel c).symm

theorem Window.component_settles {c : SimulatorIdealService.Control State} {fuel : Nat}
    {law : PMF (SimulatorIdealService.Control State)}
    (h : Settles (SimulatorIdealService.step initial terminal ideal) fuel c law) :
    Settles wstep fuel (.component c) (law.map .component) := by
  intro horizon hh
  rw [component_run, h horizon hh]

variable (state : State) (trace : History)

theorem Window.prepare_run (input : Tape) (bits acc : List Bool) :
    TimedExecution.eval wstep (bits.length + 1) (.prepare state trace input bits acc) =
      PMF.pure (.write state trace input {} (bits.reverse ++ acc)) := by
  induction bits generalizing acc with
  | nil => simp [TimedExecution.eval, Window.step]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval, Window.step, PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem Window.write_run (input output : Tape) (bits : List Bool) :
    TimedExecution.eval wstep (bits.length + 1) (.write state trace input output bits) =
      PMF.pure (.calling (NativeCode.frame state trace
        { inputTape := input,
          outputTape := FixedWidthCopy.frontier output.left (bits.reverse.map some ++
                output.current :: output.right) })) := by
  induction bits generalizing output with
  | nil =>
      cases output
      simp [TimedExecution.eval, Window.step, FixedWidthCopy.frontier, Tape.ofCells]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval, Window.step, PMF.pure_bind, ih]
      simp [push, List.reverse_cons, List.append_assoc]

theorem Window.prepare_call (input : Tape) (bits : List Bool) :
    TimedExecution.eval wstep (2 * bits.length + 2) (.prepare state trace input bits []) =
      PMF.pure (.calling (NativeCode.frame state trace (hashStart input bits))) := by
  rw [show 2 * bits.length + 2 = (bits.length + 1) + (bits.reverse.length + 1)
      by rw [List.length_reverse]; omega, eval_add, prepare_run, PMF.pure_bind, List.append_nil,
    write_run, List.reverse_reverse]
  rfl

theorem Window.call_active (frame : Configuration State)
    (h : Reification.terminal frame.control = false) :
    (wstep) (.calling frame) = (Reification.timedStep hashProgram
      (bitOracle ideal) frame).map .calling := by
  simp [Window.step, h]

theorem Window.direct (table : Table n κ) (blocks : List (Bits κ)) :
    Settles wstep (directLimit n (hashRequest blocks).length)
      (.prepare state trace (Tape.ofBits (SimulatorLookup.tableBits table)) (hashRequest blocks) [])
      ((ideal state blocks).map (fun answer => Window.exit
        (rawResponse trace (directReply table blocks answer)))) := by
  unfold directLimit
  refine Settles.pre (prepare_call initial terminal ideal state trace _ _) ?_
  refine Settles.native_map hashProgram (bitOracle ideal) Window.calling
    (call_active initial terminal ideal) (next := fun answer => PMF.pure (Window.exit
      (rawResponse trace (directReply table blocks answer))))
    (hash_run ideal state trace _ blocks) ?_
  intro answer _
  have h := component_settles initial terminal ideal
    (export_settles initial terminal ideal answer.1 ((hashRequest blocks, answer.2.toList) :: trace)
      table [] answer.2)
  rw [PMF.pure_map] at h
  exact Settles.one rfl h

theorem Window.settles (table : Table n κ) (q : Request n κ) :
    Settles wstep (windowLimit n κ table.length (packet q))
      (.start (saved state trace table) (packet q))
      ((worldLaw initial terminal ideal table state q).map (Window.exit ∘ rawResponse trace)) := by
  cases q with
  | inl blocks =>
      rw [worldLaw, PMF.map_comp, packet, windowLimit]
      exact Settles.one rfl (direct initial terminal ideal state trace table blocks)
  | inr key =>
      have h := component_settles initial terminal ideal
        (round_settles initial terminal ideal state trace table (rawQuery key))
      rw [compression_raw, PMF.map_comp, PMF.map_comp] at h
      rw [packet, windowLimit, worldLaw]
      exact Settles.one rfl h

variable (table : Table n κ) (q : Request n κ)

/-- Run the request to a fixed horizon that suffices for every possible response. -/
noncomputable def windowHorizon :
    TimedExecution.Procedure wstep Unit (Reply n κ State) :=
  TimedExecution.Procedure.ofFixed wstep
    (fun _ => .start (saved state trace table) (packet q))
    (fun _ => Window.exit ∘ rawResponse trace) (fun _ =>
      worldLaw initial terminal ideal table state q)
    (fun _ => windowLimit n κ table.length (packet q))
    (fun _ => Window.settles initial terminal ideal state trace table q _ le_rfl)

def observeWindow (n κ : Nat) (prior : History) (fallback : Configuration State)
    (w : Window State) :
    Reply n κ State := readReply n κ prior (w.ready.getD (fallback, []))

noncomputable def windowProcedure :
    TimedExecution.Procedure wstep Unit (Reply n κ State) :=
  (windowHorizon initial terminal ideal state trace table q).liftBoundary Window.boundary
    (fun _ _ _ => rfl) (Window.absorbs initial terminal ideal)
    (fun _ => observeWindow n κ trace (saved state trace table))
    (fun _ reply => read_rawResponse trace reply)
    wstep Window.boundary id (fun _ => rfl) (fun _ _ => (PMF.map_id _).symm)

noncomputable def windowCosted : PMF (Reply n κ State × Nat) :=
  (windowProcedure initial terminal ideal state trace table q).costed ()

theorem windowCosted_eq :
    (windowCosted initial terminal ideal state trace table q).map Prod.fst =
      worldLaw initial terminal ideal table state q :=
  (windowProcedure initial terminal ideal state trace table q).correct ()

theorem windowCosted_operational :
    TimedExecution.Procedure.Operational (windowProcedure initial terminal ideal
      state trace table q) := by
  apply TimedExecution.Procedure.operational_liftBoundary

theorem windowCosted_bound (result : Reply n κ State × Nat)
    (h : result ∈ (windowCosted initial terminal ideal state trace table q).support) :
    result.2 ≤ windowLimit n κ table.length (packet q) ∧
      result.1.table.length ≤ table.length + 1 ∧ result.1.calls.length ≤ 1 := by
  refine ⟨(windowProcedure initial terminal ideal state trace table q).bounded () result h, ?_⟩
  have hs : result.1 ∈ (worldLaw initial terminal ideal table state q).support := by
    rw [← windowCosted_eq initial terminal ideal state trace table q, PMF.mem_support_map_iff]
    exact ⟨result, h, rfl⟩
  cases q with
  | inl blocks =>
      rw [worldLaw, PMF.mem_support_map_iff] at hs
      obtain ⟨answer, _, he⟩ := hs
      rw [← he]
      exact ⟨Nat.le_succ _, le_rfl⟩
  | inr key =>
      rw [worldLaw, ← compressionCosted_eq, PMF.mem_support_map_iff] at hs
      obtain ⟨out, ho, he⟩ := hs
      rw [← he]
      have hb := compression_bound initial terminal ideal table state key out ho
      exact ⟨hb.2.1, hb.2.2.1⟩

end Foundation.Hash.Native.SimulatorUniform
