module

public import Foundation.Hash.Native.Simulator.UniformTransfer

/-!
# Returning cached, sampled and ideal responses

From the three response sources (cached, local fair bits, external
capability) to the persisted table, physical output and exact history.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Stack

def result (state : State) (trace : History) (table : Table n κ) (value : Bits n) : Runtime State :=
  .work state trace (rows table) (.done value.toList)

def inserted (state : State) (trace : History) (table : Table n κ) (query : Key n κ)
    (value : Bits n) : Runtime State := result state trace ((query, value) :: table) value

noncomputable def respond (ideal : Ideal n κ State) (state : State) (trace : History)
    (table : Table n κ) (query : Key n κ) : Option (List (Bits κ)) → PMF (Runtime State)
  | none => (uniform (Bits n)).map (inserted state trace table query)
  | some blocks => (ideal state blocks).map fun answer =>
      inserted answer.1 ((hashRequest blocks, answer.2.toList) :: trace) table query answer.2

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (state : State) (trace : History) (table : Table n κ) (query : Key n κ)

theorem response_branches :
    (compressionLaw initial terminal ideal table state query).map (encodeFinal trace) =
      match table.lookup query with
      | some value => PMF.pure (result state trace table value)
      | none => respond ideal state trace table query
        (terminalMessage initial terminal table query) := by
  rw [compressionLaw, compressionSimulator_eq]
  cases hl : table.lookup query with
  | some value =>
      simp only [PMF.pure_map, replyFor, callsFor, hl, encodeFinal]
      rfl
  | none =>
      by_cases ht : query.2.1 = true ∧ query.2.2 = terminal
      · cases hm : messagePrefix initial table table.length query.1 <;>
          simp only [if_pos ht, PMF.map_comp, Function.comp_def, encodeFinal, replyFor,
            callsFor, hl, terminalMessage, hm, respond] <;> rfl
      · simp only [if_neg ht, PMF.map_comp, Function.comp_def, encodeFinal, replyFor,
          callsFor, hl, terminalMessage, respond]
        rfl

local notation "roundStep" => tick (bitOracle ideal)
local notation "ctx" => context initial terminal query

theorem cached_response (value : Bits n) :
    Settles roundStep (n + 1) (.work state trace (rows table) (.emit value.toList.reverse []))
      (PMF.pure (result state trace table value)) := by
  have he := emit_run (bitOracle ideal) state trace (rows table) value.toList.reverse []
  rw [List.length_reverse, Bits.length_toList, List.reverse_reverse, List.append_nil] at he
  exact Settles.pre (m := 0) he (Settles.done rfl)

theorem insert_response (value : Bits n) :
    Settles roundStep (insertionTime n) (.work state trace (rows table)
      (.insert ctx value.toList.reverse))
      (PMF.pure (inserted state trace table query value)) := by
  rw [insertionTime, Nat.add_comm]
  exact Settles.one rfl (cached_response ideal state trace ((query, value) :: table) value)

theorem local_response :
    Settles roundStep (localTime n)
      (.work state trace (rows table) (.draw ctx (ctx).initial []))
      (respond ideal state trace table query none) := by
  have hd := draw_run (bitOracle ideal) state trace (rows table) ctx (ctx).initial [] n
    (by simp [context])
  simp only [List.append_nil] at hd
  intro horizon hh
  rw [show horizon = (n + 1) + (horizon - (n + 1)) by unfold localTime at hh; omega,
    eval_add, hd, PMF.bind_map, respond]
  simp only [Function.comp_def]
  have htime : insertionTime n ≤ horizon - (n + 1) := by unfold localTime at hh; omega
  simp_rw [insert_response initial terminal ideal state trace table query _ _ htime]
  rfl

theorem read_response (value : Bits n) :
    Settles roundStep (localTime n)
      (.work state trace (rows table) (.read ctx (Machine.Tape.ofPacket value.toList) []))
      (PMF.pure (inserted state trace table query value)) := by
  have h := read_run (bitOracle ideal) state trace (rows table) ctx value.toList []
  rw [Bits.length_toList, List.append_nil] at h
  exact Settles.pre h (insert_response initial terminal ideal state trace table query value)

theorem call_active (cfg : Context) (frame : Configuration State)
    (h : Reification.terminal frame.control = false) :
    roundStep (.call (rows table) cfg frame) =
      (Reification.timedStep hashProgram (bitOracle ideal) frame).map (.call (rows table) cfg) := by
  simp [tick, h]

theorem hash_response (blocks : List (Bits κ)) :
    Settles roundStep (transferTime n (hashRequest blocks).length)
      (.work state trace (rows table) (.prepare ctx (hashRequest blocks) []))
      (respond ideal state trace table query (some blocks)) := by
  rw [transferTime, respond]
  refine Settles.pre (prepare_call (bitOracle ideal) state trace (rows table) ctx
    (hashRequest blocks)) ?_
  refine Settles.native_map hashProgram (bitOracle ideal) (Runtime.call (rows table) ctx)
    (call_active ideal table ctx)
    (next := fun answer => PMF.pure
      (inserted answer.1 ((hashRequest blocks, answer.2.toList) :: trace) table query answer.2))
    (hash_run ideal state trace {} blocks) ?_
  intro answer _
  exact Settles.one rfl (read_response initial terminal ideal answer.1
    ((hashRequest blocks, answer.2.toList) :: trace) table query answer.2)

end Stack
end Foundation.Hash.Native.SimulatorUniform
