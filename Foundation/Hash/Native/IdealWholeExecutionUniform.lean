module

public import Foundation.Hash.Native.IdealWholeExecution
public import Foundation.Hash.Native.Simulator.UniformSpace

/-!
# A uniform service for the two ideal interfaces

A width-independent, two-window service. The first wire bit routes the
request. A direct call retains the private table and uses one disposable
record as a response buffer. A compression call works on the actual retained
table. Both branches use the same bit-stack program and external capability.
The timer bounds execution but is not an operand of the transition.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Dual

inductive Runtime (State : Type)
  | dispatch (initial terminal : List Bool) (table : Stack.Rows) (state : State)
      (trace : History) (raw : List Bool)
  | active (saved : Option Stack.Rows) (body : Stack.Runtime State)

def scratch : Stack.Context := ⟨[], [], ⟨[], false, []⟩⟩

noncomputable def tick (oracle : BitOracle State) : Runtime State → PMF (Runtime State)
  | .dispatch initial terminal table state trace (true :: raw) =>
      PMF.pure (.active none (Stack.begin initial terminal table state trace raw))
  | .dispatch _ _ table state trace (false :: raw) =>
      PMF.pure (.active (some table) (.work state trace [] (.prepare scratch raw [])))
  | .dispatch _ _ table state trace [] =>
      PMF.pure (.active none (.work state trace table (.done [])))
  | .active held body => (Stack.tick oracle body).map (.active held)

def boundary : Runtime State → Bool
  | .dispatch .. => false
  | .active _ body => Stack.boundary body

/-- Direct calls discard the temporary response record. The retained
cursor is the same one that entered this invocation. -/
def unload : Runtime State → Stack.Runtime State
  | .dispatch _ _ table state trace _ => .work state trace table (.done [])
  | .active (some table) (.work state trace _ cmd) => .work state trace table cmd
  | .active _ body => body

def scratchExit (state : State) (trace : History) (value : Bits n) : Stack.Runtime State :=
  .work state trace [⟨scratch.key, value.toList.reverse⟩] (.done value.toList)

def exit (prior : History) (q : Request n κ) (reply : Reply n κ State) : Runtime State :=
  match q with
  | .inr _ => .active none (Stack.encodeFinal prior reply)
  | .inl _ => .active (some (Stack.rows reply.table))
      (scratchExit reply.state (reply.calls.reverse.map encodePair ++ prior) reply.value)

theorem unload_exit (prior : History) (q : Request n κ) (reply : Reply n κ State) :
    unload (exit prior q reply) = Stack.encodeFinal prior reply := by
  cases q <;> rfl

theorem ready_exit (prior : History) (q : Request n κ) (reply : Reply n κ State) :
    boundary (exit prior q reply) = true := by cases q <;> rfl

theorem absorbing (oracle : BitOracle State) (runtime : Runtime State)
    (h : boundary runtime = true) :
    tick oracle runtime = PMF.pure runtime := by
  cases runtime with
  | dispatch => cases h
  | active table body => rw [tick, Stack.absorbing oracle body h, PMF.pure_map]

theorem active_settles (oracle : BitOracle State) (saved : Option Stack.Rows)
    {fuel : Nat} {body : Stack.Runtime State} {law : PMF (Stack.Runtime State)}
    (h : Settles (Stack.tick oracle) fuel body law) :
    Settles (tick oracle) fuel (.active saved body) (law.map (.active saved)) := by
  intro horizon hh
  rw [← eval_map (Stack.tick oracle) (tick oracle) (Runtime.active saved)
      (fun _ => rfl) horizon body, h horizon hh]

def budget (n κ count length : Nat) := uniformTime n κ count + transferTime n length + 1

variable (ideal : Ideal n κ State) (state : State) (prior : History)
local notation "machine" => Stack.tick (bitOracle ideal)

/-- The direct window sends the whole message to the capability, without
consulting, replacing or extending the retained table. -/
theorem read_scratch (value : Bits n) :
    Settles machine (localTime n)
      (.work state prior [] (.read scratch (Machine.Tape.ofPacket value.toList) []))
      (PMF.pure (scratchExit state prior value)) := by
  have h := Stack.read_run (bitOracle ideal) state prior [] scratch value.toList []
  rw [Bits.length_toList, List.append_nil] at h
  have he := Stack.emit_run (bitOracle ideal) state prior [⟨scratch.key, value.toList.reverse⟩]
    value.toList.reverse []
  rw [List.length_reverse, Bits.length_toList, List.reverse_reverse, List.append_nil] at he
  rw [localTime, insertionTime, Nat.add_comm 1]
  exact Settles.pre h (Settles.one rfl (Settles.pre (m := 0) he (Settles.done rfl)))

theorem direct (blocks : List (Bits κ)) :
    Settles machine (transferTime n (hashRequest blocks).length)
      (.work state prior [] (.prepare scratch (hashRequest blocks) []))
      ((ideal state blocks).map (fun answer =>
        scratchExit answer.1 ((hashRequest blocks, answer.2.toList) :: prior) answer.2)) := by
  rw [transferTime]
  refine Settles.pre (Stack.prepare_call (bitOracle ideal) state prior [] scratch
    (hashRequest blocks)) ?_
  refine Settles.native_map hashProgram (bitOracle ideal) (Stack.Runtime.call [] scratch)
    (Stack.call_active ideal [] scratch)
    (next := fun answer => PMF.pure
      (scratchExit answer.1 ((hashRequest blocks, answer.2.toList) :: prior) answer.2))
    (hash_run ideal state prior {} blocks) ?_
  intro answer _
  exact Settles.one rfl (read_scratch ideal answer.1
    ((hashRequest blocks, answer.2.toList) :: prior) answer.2)

variable (initial : Bits n) (terminal : Bits κ) (table : Table n κ)

theorem settles (q : Request n κ) :
    Settles (tick (bitOracle ideal)) (budget n κ table.length (packet q).length)
      (.dispatch initial.toList terminal.toList (Stack.rows table) state prior (packet q))
      ((worldLaw initial terminal ideal table state q).map (exit prior q)) := by
  rw [budget]
  cases q with
  | inl blocks =>
      have h := active_settles (bitOracle ideal) (some (Stack.rows table))
        (direct ideal state prior blocks)
      rw [PMF.map_comp] at h
      rw [worldLaw, PMF.map_comp, packet]
      refine Settles.one rfl (h.mono ?_)
      rw [List.length_cons]
      unfold transferTime
      omega
  | inr query =>
      have h := active_settles (bitOracle ideal) none
        (Stack.typed_settles initial terminal ideal state prior table query)
      rw [PMF.map_comp] at h
      rw [worldLaw, packet]
      exact Settles.one rfl (h.mono (Nat.le_add_right _ _))

end Dual
end Foundation.Hash.Native.SimulatorUniform
