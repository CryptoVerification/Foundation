module

public import Foundation.Hash.Native.IdealWholeExecutionResources
public import Foundation.Oracle.ServicePacketBounds
public import Foundation.Oracle.ServiceReachability

/-!
# Linking a finite caller to the ideal service

Link a finite caller to the uniform two-window controller. The loader
returns the actual response stack. Projecting saved rows and the trace to
typed values is an observation of a completed execution.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Dual

local notation "Private" => Table n κ × State
local notation "Message" => List (Bits κ)
local notation "Public" => Request n κ
local notation "Answer" => Bits n
variable {A : Type}


def codec (n κ : Nat) (encode : A → List Bool) : ServiceCompiler.Codec (Request n κ) (Bits n) A :=
  ⟨packet, Bits.toList, encode⟩

def extract (n κ count length : Nat) (out : Runtime State × Nat) :
    ServiceCompiler.Reply (Table n κ × State) (List (Bits κ)) (Bits n) :=
  let body := unload out.1
  let reply := Stack.observe n κ [] body
  ⟨(reply.table, reply.state), (collect body).2, reply.calls, out.2, peak n κ count length 0⟩

def exchange (reply : Reply n κ State) : ServiceCompiler.Exchange Private Answer Message Answer :=
  ((reply.table, reply.state), reply.value, reply.calls)

theorem extract_exit (count length : Nat) (q : Public) (reply : Reply n κ State) (time : Nat) :
    extract n κ count length (exit [] q reply, time) =
      ⟨(reply.table, reply.state), reply.value.toList, reply.calls, time,
        peak n κ count length 0⟩ := by
  simp only [extract, unload_exit, Stack.observe_final]
  rfl

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)

noncomputable def handler : ServiceCompiler.Handler Private Message Answer :=
  fun s raw =>
    (stopped (bitOracle ideal) initial.toList terminal.toList (store ⟨s.1, s.2, []⟩) raw).map
      (extract n κ s.1.length raw.length)

noncomputable def interface : ServiceCompiler.Interface Public Answer Private Message Answer :=
  fun s q => (worldLaw initial terminal ideal s.1 s.2 q).map exchange

theorem matches_service (encode : A → List Bool) :
    ServiceCompiler.Matches (codec n κ encode) (handler initial terminal ideal)
      (interface initial terminal ideal) := by
  intro s q
  change ((stopped (bitOracle ideal) initial.toList terminal.toList
      (store ⟨s.1, s.2, []⟩) (packet q)).map
        (extract n κ s.1.length (packet q).length)).map ServiceCompiler.Reply.erase =
      ((worldLaw initial terminal ideal s.1 s.2 q).map exchange).map (codec n κ encode).packet
  let read := fun r : Runtime State => (extract n κ s.1.length (packet q).length (r, 0)).erase
  have h := congrArg (PMF.map read) (stopped_eq initial terminal ideal ⟨s.1, s.2, []⟩ q)
  simp only [PMF.map_comp, Function.comp_def, read, extract_exit] at h
  rw [PMF.map_comp, PMF.map_comp]
  exact h

def retained (s : Private) := 1 + n + κ + Stack.measureRows (· + ·) (Stack.rows s.1)

def lowerBits (call : Call n κ) := (hashRequest call.1).length + call.2.toList.length

def limits (n κ count room : Nat) : ServiceCompiler.Limits (List (Bits κ)) (Bits n) :=
  ⟨budget n κ count room, peak n κ count room 0, 1, lowerBits, room + requestLimit κ count + n⟩

theorem retained_bound (s : Private) (count room : Nat) (h : s.1.length ≤ count) :
    retained s ≤ peak n κ count room 0 := by
  have hs : Stack.measureRows max (Stack.rows s.1) ≤ capacity n κ count room 0 :=
    (Stack.rows_extent s.1).trans (by unfold capacity; omega)
  have hr := Stack.rows_cells _ _ hs
  have hb : 1 + n + κ ≤ capacity n κ count room 0 := by unfold capacity; omega
  unfold retained peak
  nlinarith

theorem worldLaw_bounds (s : Private) (q : Public) (reply : Reply n κ State)
    (hs : reply ∈ (worldLaw initial terminal ideal s.1 s.2 q).support) :
    reply.table.length ≤ s.1.length + 1 ∧ reply.calls.length ≤ 1 ∧
      ∀ entry ∈ reply.calls, lowerBits entry ≤ (packet q).length +
        requestLimit κ s.1.length + n := by
  cases q with
  | inl blocks =>
      rw [worldLaw, PMF.mem_support_map_iff] at hs
      obtain ⟨answer, _, rfl⟩ := hs
      refine ⟨Nat.le_succ _, le_rfl, ?_⟩
      intro entry he
      rw [directReply, List.mem_singleton] at he
      subst entry
      simp only [lowerBits, Bits.length_toList, packet, List.length_cons]
      omega
  | inr query =>
      rw [worldLaw, ← compressionCosted_eq, PMF.mem_support_map_iff] at hs
      obtain ⟨out, ho, rfl⟩ := hs
      have h := compression_bound initial terminal ideal s.1 s.2 query out ho
      refine ⟨h.2.1, h.2.2.1, ?_⟩
      intro entry he
      have hl := Nat.mul_le_mul_right (2 * κ + 2) (h.2.2.2 entry he).1
      rw [lowerBits, hashRequest_length, Bits.length_toList, requestLimit]
      omega

theorem traffic_bound (entries : List (Call n κ)) (h : entries.length ≤ 1) (cap : Nat)
    (hb : ∀ entry ∈ entries, lowerBits entry ≤ cap) :
    ServiceCompiler.traffic lowerBits entries ≤ cap := by
  cases entries with
  | nil => exact Nat.zero_le _
  | cons entry rest =>
      have hr : rest = [] := List.length_eq_zero_iff.mp
        (by simp only [List.length_cons] at h; omega)
      subst rest
      simpa [ServiceCompiler.traffic] using hb entry (by simp)

noncomputable def contract (encode : A → List Bool) (count room : Nat) :
    ServiceCompiler.LocalBounds (codec n κ encode) (handler initial terminal ideal)
      retained (limits n κ count room) room where
  inv := fun t s => s.1.length + t ≤ count
  idle := by intro t s h; omega
  retained := by
    intro t s h
    exact retained_bound s count room (by omega)
  access := by
    intro t s h code frame machine q hc step r hr
    have hl : (packet q).length ≤ room := (ServiceCompiler.packet_length step).trans hc
    have hm : s.1.length ≤ count := by omega
    rw [handler, PMF.mem_support_map_iff] at hr
    obtain ⟨out, ho, rfl⟩ := hr
    obtain ⟨ht, reply, hs, he⟩ :=
      stopped_bound initial terminal ideal ⟨s.1, s.2, []⟩ q out ho
    have hf := worldLaw_bounds initial terminal ideal s q reply hs
    rw [show out = (exit [] q reply, out.2) from Prod.ext he rfl, extract_exit]
    refine ⟨?_, ht.trans (budget_mono le_rfl le_rfl hm hl),
      peak_mono le_rfl le_rfl hm hl le_rfl, hf.2.1, ?_, reply.value, rfl⟩
    · change reply.table.length + t ≤ count
      have hu := hf.1
      omega
    · refine (traffic_bound reply.calls hf.2.1 _ hf.2.2).trans ?_
      change _ ≤ room + requestLimit κ count + n
      unfold requestLimit
      gcongr

end Dual
end Foundation.Hash.Native.SimulatorUniform
