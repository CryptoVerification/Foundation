module

public import Foundation.Hash.Native.IdealWholeExecutionUniform
public import Foundation.Oracle.StateMap

/-!
# Adaptive calls to a persistent ideal service

Adaptive interaction with a physical, persistent two-window machine.
The caller observes only the returned wire bits. The next invocation starts
with the previously saved row cursor, opaque state and reverse trace.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Dual

structure Memory (State : Type) where
  table : Stack.Rows
  state : State
  trace : History

def collect : Stack.Runtime State → Memory State × List Bool
  | .work state trace table (.done output) => (⟨table, state, trace⟩, output)
  | .work state trace table _ => (⟨table, state, trace⟩, [])
  | .call table _ frame => (⟨table, frame.state, frame.reverseTrace⟩, [])

/-- The horizon is obtained from the public buffer lengths. The transition
does not receive this value or any typed query. -/
noncomputable def stopped (oracle : BitOracle State) (initial terminal : List Bool)
    (s : Memory State) (raw : List Bool) : PMF (Runtime State × Nat) :=
  runToBoundary (tick oracle) boundary
    (budget initial.length terminal.length s.table.length raw.length)
    (.dispatch initial terminal s.table s.state s.trace raw)

structure Journal (n κ : Nat) (State : Type) where
  table : Table n κ
  state : State
  trace : History

def store (s : Journal n κ State) : Memory State := ⟨Stack.rows s.table, s.state, s.trace⟩

def logReply (prior : History) (reply : Reply n κ State) : Journal n κ State × List Bool :=
  (⟨reply.table, reply.state, reply.calls.reverse.map encodePair ++ prior⟩, reply.value.toList)

theorem collect_exit (prior : History) (q : Request n κ) (reply : Reply n κ State) :
    collect (unload (exit prior q reply)) =
      (store (logReply prior reply).1, (logReply prior reply).2) := by
  rw [unload_exit]
  rfl

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)

theorem stopped_eq (s : Journal n κ State) (q : Request n κ) :
    (stopped (bitOracle ideal) initial.toList terminal.toList (store s) (packet q)).map Prod.fst =
      (worldLaw initial terminal ideal s.table s.state q).map (exit s.trace q) := by
  let P := TimedExecution.Procedure.ofFixed (tick (bitOracle ideal))
    (fun _ : Unit => .dispatch initial.toList terminal.toList
      (Stack.rows s.table) s.state s.trace (packet q))
    (fun _ => exit s.trace q) (fun _ => worldLaw initial terminal ideal s.table s.state q)
    (fun _ => budget n κ s.table.length (packet q).length)
    (fun _ => settles ideal s.state s.trace initial terminal s.table q _ le_rfl)
  have hl : (store s).table.length = s.table.length := by simp [store, Stack.rows]
  rw [stopped, Bits.length_toList, Bits.length_toList, hl]
  exact P.stopped_frames () boundary (fun reply _ => ready_exit _ _ reply)
    (absorbing (bitOracle ideal))

theorem stopped_bound (s : Journal n κ State) (q : Request n κ) (out : Runtime State × Nat)
    (h : out ∈ (stopped (bitOracle ideal) initial.toList terminal.toList (store s)
        (packet q)).support) :
    out.2 ≤ budget n κ s.table.length (packet q).length ∧
      ∃ reply ∈ (worldLaw initial terminal ideal s.table s.state q).support, out.1 =
        exit s.trace q reply := by
  constructor
  · have hl : (store s).table.length = s.table.length := by simp [store, Stack.rows]
    rw [stopped, Bits.length_toList, Bits.length_toList, hl] at h
    exact runToBoundary_bounded _ _ _ _ _ h
  · have hf : out.1 ∈ ((stopped (bitOracle ideal) initial.toList terminal.toList
        (store s) (packet q)).map Prod.fst).support := by
      rw [PMF.mem_support_map_iff]
      exact ⟨out, h, rfl⟩
    rw [stopped_eq, PMF.mem_support_map_iff] at hf
    obtain ⟨reply, hr, he⟩ := hf
    exact ⟨reply, hr, he.symm⟩

noncomputable def physical : Oracle (Request n κ) (List Bool) (Memory State) :=
  fun s q => (stopped (bitOracle ideal) initial.toList terminal.toList s (packet q)).map
    (fun out => collect (unload out.1))

noncomputable def journal : Oracle (Request n κ) (List Bool) (Journal n κ State) :=
  fun s q => (worldLaw initial terminal ideal s.table s.state q).map (logReply s.trace)

theorem physical_step (s : Journal n κ State) (q : Request n κ) :
    physical initial terminal ideal (store s) q =
      (journal initial terminal ideal s q).map (fun out => (store out.1, out.2)) := by
  have h := congrArg (PMF.map (collect ∘ unload)) (stopped_eq initial terminal ideal s q)
  simpa only [physical, journal, PMF.map_comp, Function.comp_def, collect_exit] using h

def project (s : Journal n κ State) : Table n κ × State := (s.table, s.state)

theorem journal_step (s : Journal n κ State) (q : Request n κ) :
    (journal initial terminal ideal s q).map (fun out => (project out.1, out.2)) =
      Program.adaptOracle id Bits.toList (idealWorld ideal initial terminal) (project s) q := by
  rw [journal, Program.adaptOracle, id_eq, project, ← worldLaw_projection,
    PMF.map_comp, PMF.map_comp]
  rfl

variable {Result : Type*} (p : Program (Request n κ) (List Bool) Result) (s : Journal n κ State)

/-- Exact joint law with both histories, all private state, and the result.
This includes adaptively interleaved requests and the caller's own coins. -/
theorem adaptive_joint :
    p.run (physical initial terminal ideal) (store s) =
      (p.run (journal initial terminal ideal) s).map (Program.mapState store) := by
  symm
  exact Program.run_state_map store _ _ (fun t q =>
    (physical_step initial terminal ideal t q).symm) p s

def decode (n κ : Nat) (mem : Memory State) : Table n κ × State :=
  (mem.table.map (Stack.readRow n κ), mem.state)

theorem decode_store (s : Journal n κ State) : decode n κ (store s) = project s := by
  simp [decode, store, Stack.rows, List.map_map, Function.comp_def, Stack.readRow_rowBits, project]

/-- Ideal counterpart of `nativeWorld_adaptive_run` with a single controller
and a shared physical table. Only the internal capability trace is hidden. -/
theorem adaptive_run :
    (p.run (physical initial terminal ideal) (store s)).map (Program.mapState (decode n κ)) =
      p.run (Program.adaptOracle id Bits.toList (idealWorld ideal initial terminal))
        (project s) := by
  rw [adaptive_joint, PMF.map_comp, ← Program.run_state_map project _ _
    (journal_step initial terminal ideal) p s]
  simp only [Program.mapState, Function.comp_def, decode_store]
  rfl

end Dual
end Foundation.Hash.Native.SimulatorUniform
