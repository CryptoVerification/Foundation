module

public import Foundation.Hash.Native.Simulator.IdealService
public import Foundation.Oracle.Packet.ResponseServiceOperational

/-!
# A native handler for the ideal service

Use the concrete first-ready law inside the reusable caller. The waiting
service starts with the caller already awaiting a raw packet. It charges
ownership transfer, the actual component duration, and every response load
and release step. The saved frame at the exit is suitable for another round.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}

variable {State : Type} (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (state : State) (trace : History) (table : Table n κ) (request : List Bool)

def readResult (fallback : Configuration State) (c : Control State) :
    Configuration State × List Bool :=
  (ready c).getD (fallback, [])

/-- Run the service until the packet response is ready, retaining the actual elapsed cost. -/
noncomputable def execution :
    TimedExecution.Procedure (step initial terminal ideal) Unit (Configuration State × List Bool) :=
  let bounded : TimedExecution.Procedure (step initial terminal ideal) Unit
      (Configuration State × List Bool) :=
    TimedExecution.Procedure.ofFixed (step initial terminal ideal)
      (fun _ => beginRound (saved state trace table) request)
      (fun _ => asControl) (fun _ => specification initial terminal ideal state trace table request)
      (fun _ => roundLimit n κ table.length)
      (fun _ => round_settles initial terminal ideal state trace table request _ le_rfl)
  bounded.liftBoundary boundary
    (fun _ _ _ => rfl) (absorbing initial terminal ideal)
    (fun _ => readResult (saved state trace table)) (fun _ _ => rfl)
    (step initial terminal ideal) boundary id (fun _ => rfl) (fun _ _ => (PMF.map_id _).symm)

theorem execution_costed :
    (execution initial terminal ideal state trace table request).costed () =
      (runToBoundary (step initial terminal ideal) boundary (roundLimit n κ table.length)
        (beginRound (saved state trace table) request)).map
        (fun result => (readResult (saved state trace table) result.1, result.2)) := rfl

theorem execution_operational :
    TimedExecution.Procedure.Operational (execution initial terminal ideal state
      trace table request) := by
  apply TimedExecution.Procedure.operational_liftBoundary (targetBoundary := boundary)
  · exact fun _ _ _ => rfl
  · exact absorbing initial terminal ideal
  · exact fun _ _ => rfl
  · exact fun _ => rfl
  · exact fun _ _ => (PMF.map_id _).symm

noncomputable def handler : PacketResponseService.Handler (step initial terminal ideal) ready where
  execution := execution initial terminal ideal state trace table request
  ready_exit := fun _ => rfl
  read := readResult (saved state trace table)
  read_exit := fun _ => rfl
  responseCap := n
  response_bound := specification_bound initial terminal ideal state trace table request

theorem handler_exact :
    (handler initial terminal ideal state trace table request).ExactFirstReady := rfl

variable {Source : Type*} (callerCode : Code) (callerOracle : BitOracle Source)
    (caller : Machine.Configuration) (callerState : Source) (callerTrace : History)

abbrev Caller (State : Type) (Source : Type*) :=
  PacketResponseSource.Control (Control State) Source (Configuration State)

noncomputable def callerStep : Caller State Source → PMF (Caller State Source) :=
  PacketResponseSource.step (step initial terminal ideal) beginRound ready callerCode callerOracle

noncomputable def service :
    TimedExecution.Procedure (callerStep initial terminal ideal callerCode callerOracle) Unit
      (Configuration State × Configuration Source) :=
  PacketResponseService.service (step initial terminal ideal) beginRound ready
    (absorbing initial terminal ideal) callerCode callerOracle caller
      callerState callerTrace request
    (handler initial terminal ideal state trace table request)

local notation "serve" => service initial terminal ideal state trace table request
  callerCode callerOracle caller callerState callerTrace
local notation "callerNext" => callerStep initial terminal ideal callerCode callerOracle

theorem service_entry :
    (serve).entry () = .processing caller callerState callerTrace request
      (beginRound (saved state trace table) request) := rfl

theorem service_semantics :
    (serve).semantics () =
      (specification initial terminal ideal state trace table request).map fun output =>
        (output.1, NativeCallback.resumed caller callerState callerTrace request output.2) := by
  apply PacketResponseService.service_semantics

theorem service_costed :
    (serve).costed () =
      ((execution initial terminal ideal state trace table request).costed ()).map fun result =>
        ((result.1.1, NativeCallback.resumed caller callerState callerTrace request result.1.2),
          result.2 + (3 * result.1.2.length + 4)) := by
  apply PacketResponseService.service_costed_of_exact
  exact handler_exact initial terminal ideal state trace table request

/-- Transfer the pending request to the service in one deterministic caller step. -/
noncomputable def ownership :
    TimedExecution.Procedure callerNext Unit Unit :=
  TimedExecution.Procedure.ofFixed callerNext
    (fun _ => PacketResponseSource.Control.source (saved state trace table)
      ⟨callerState, .awaiting caller request, callerTrace⟩)
    (fun _ _ => (serve).entry ()) (fun _ => PMF.pure ()) (fun _ => 1)
    (by
      intro _
      simp only [TimedExecution.eval, callerStep, PacketResponseSource.step,
        PMF.pure_bind, PMF.pure_map]
      rfl)

noncomputable def waitingService :
    TimedExecution.Procedure callerNext Unit (Configuration State × Configuration Source) :=
  ((ownership initial terminal ideal state trace table request callerCode callerOracle caller
      callerState callerTrace).seq
    serve (fun _ middle _ => by cases middle; rfl)
    (fun _ => roundLimit n κ table.length + (3 * n + 4))
    (fun _ _ _ => le_rfl)).observe Prod.snd
    (fun _ output => PacketResponseSource.Control.source output.1 output.2)
    (fun _ output _ => by rcases output with ⟨⟨⟩, _⟩; rfl)

local notation "waiting" => waitingService initial terminal ideal state trace table request
  callerCode callerOracle caller callerState callerTrace

theorem waiting_entry :
    (waiting).entry () = .source (saved state trace table) ⟨callerState,
      .awaiting caller request, callerTrace⟩ := rfl

theorem waiting_budget : (waiting).budget () =
    1 + (roundLimit n κ table.length + (3 * n + 4)) := rfl

theorem waiting_semantics :
    (waiting).semantics () =
      (specification initial terminal ideal state trace table request).map fun output =>
        (output.1, NativeCallback.resumed caller callerState callerTrace request output.2) := by
  rw [← service_semantics initial terminal ideal state trace table request callerCode callerOracle
    caller callerState callerTrace]
  simp only [waitingService, ownership, TimedExecution.Procedure.observe,
    TimedExecution.Procedure.seq,
    TimedExecution.Procedure.ofFixed, PMF.pure_bind, PMF.map_comp, Function.comp_def]
  exact PMF.map_id _

theorem waiting_costed :
    (waiting).costed () =
      ((execution initial terminal ideal state trace table request).costed ()).map fun result =>
        ((result.1.1, NativeCallback.resumed caller callerState callerTrace request result.1.2),
          1 + (result.2 + (3 * result.1.2.length + 4))) := by
  simp only [waitingService, ownership, TimedExecution.Procedure.observe,
    TimedExecution.Procedure.seq,
    TimedExecution.Procedure.ofFixed, PMF.pure_map, PMF.pure_bind, PMF.map_comp, Function.comp_def]
  rw [service_costed, PMF.map_comp]
  rfl

theorem waiting_operational : TimedExecution.Procedure.Operational waiting := by
  apply TimedExecution.Procedure.operational_observe
  apply TimedExecution.Procedure.operational_seq
  · apply TimedExecution.Procedure.operational_ofFixed
  · apply PacketResponseService.service_operational

theorem waiting_law (horizon : Nat) (h : 1 + (roundLimit n κ table.length +
      (3 * n + 4)) ≤ horizon) :
    TimedExecution.eval callerNext horizon
      (.source (saved state trace table) ⟨callerState, .awaiting caller request, callerTrace⟩) =
      ((waiting).costed ()).bind (fun result =>
        TimedExecution.eval callerNext (horizon - result.2) (.source result.1.1 result.1.2)) :=
  (waiting).law () horizon h

theorem waiting_typed (query : Key n κ) :
    (waitingService initial terminal ideal state trace table (rawQuery query)
      callerCode callerOracle caller callerState callerTrace).semantics () =
      (compressionSimulator ideal initial terminal (table, state) query).map fun result =>
        ((packAnswer initial terminal trace table query result).1,
          NativeCallback.resumed caller callerState callerTrace
            (rawQuery query) result.2.toList) := by
  rw [waiting_semantics, specification_typed, PMF.map_comp]
  rfl

end Foundation.Hash.Native.SimulatorIdealService
