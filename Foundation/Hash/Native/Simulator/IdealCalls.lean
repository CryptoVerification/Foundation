module

public import Foundation.Hash.Native.Simulator.IdealResources

/-!
# Ideal calls on supported execution prefixes

A call occurs on a supported execution precisely on a cache miss with
successful reconstruction. The preceding and following concrete histories
pin down the actual transmitted packet and its response.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}
open Resources
variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)

def CanInvoke (fuel : Nat) (start : Control State) : Prop :=
  ∃ elapsed < fuel, ∃ before ∈ (TimedExecution.eval (step initial terminal ideal)
    elapsed start).support,
    ∃ after ∈ (step initial terminal ideal before).support,
      Invocation initial terminal ideal before after

theorem invoked_of_longer (fuel : Nat) (start final : Control State)
    (hs : final ∈ (TimedExecution.eval (step initial terminal ideal) fuel start).support)
    (hl : (frameOf start).reverseTrace.length < (frameOf final).reverseTrace.length) :
    CanInvoke initial terminal ideal fuel start := by
  induction fuel generalizing start with
  | zero =>
      rw [TimedExecution.eval, PMF.mem_support_pure_iff] at hs
      subst final
      exact False.elim (Nat.lt_irrefl _ hl)
  | succ fuel ih =>
      rw [TimedExecution.eval, PMF.mem_support_bind_iff] at hs
      obtain ⟨middle, hm, hf⟩ := hs
      rcases step_account initial terminal ideal start middle hm with ⟨_, ht⟩ | hc
      · rw [ht] at hl
        obtain ⟨elapsed, he, before, hb, after, ha, hc⟩ := ih middle hf hl
        refine ⟨elapsed + 1, Nat.succ_lt_succ he, before, ?_, after, ha, hc⟩
        rw [TimedExecution.eval, PMF.mem_support_bind_iff]
        exact ⟨middle, hm, hb⟩
      · exact ⟨0, Nat.succ_pos _, start, by simp [TimedExecution.eval], middle, hm, hc⟩

variable {Backend : Type} (backend : Ideal n κ Backend) (state : Backend)
    (trace : History) (table : Table n κ) (request : List Bool)

theorem invocation_packet (elapsed : Nat) (he : elapsed < roundLimit n κ table.length)
    (before after : Control Backend)
    (hb : before ∈ (TimedExecution.eval (step initial terminal backend) elapsed
      (beginRound (saved state trace table) request)).support)
    (ha : after ∈ (step initial terminal backend before).support)
    (hc : Invocation initial terminal backend before after) :
    ∃ query blocks, parseQuery n κ request = some query ∧ table.lookup query = none ∧
      terminalMessage initial terminal table query = some blocks ∧
      ∃ answer ∈ (backend state blocks).support,
        SamePrivate (saved state trace table) (frameOf before) ∧
        (frameOf after).state = answer.1 ∧
        (frameOf after).reverseTrace = (hashRequest blocks, answer.2.toList) :: trace := by
  have hf : after ∈ (TimedExecution.eval (step initial terminal backend) (elapsed + 1)
      (beginRound (saved state trace table) request)).support := by
    rw [show elapsed + 1 = elapsed + (1 : Nat) from rfl, eval_add, PMF.mem_support_bind_iff]
    refine ⟨before, hb, ?_⟩
    simpa [TimedExecution.eval] using ha
  obtain ⟨out, ho, hs⟩ := intermediate_private initial terminal backend state trace table request
    (elapsed + 1) he after hf
  have hp : Advances (saved state trace table) (frameOf before) :=
    eval_advances initial terminal backend _ _ _ hb
  have hlen := specification_calls initial terminal backend state trace table request out ho
  have hi := (invocation_iff initial terminal backend before after ha).mp hc
  have prev : SamePrivate (saved state trace table) (frameOf before) := by
    rcases hp with hp | hp
    · exact hp
    change trace.length < (frameOf before).reverseTrace.length at hp
    rcases hs with ⟨_, ht⟩ | ⟨_, ht⟩
    · change trace = (frameOf after).reverseTrace at ht
      rw [← ht] at hi
      omega
    · rw [ht] at hi
      omega
  have next : SamePrivate (frameOf after) out.1 := by
    rcases hs with ⟨_, ht⟩ | hs
    · rw [← ht, ← prev.2] at hi
      omega
    exact hs
  obtain ⟨segment, frame, machine, raw, result, rfl, _, _, hresult, rfl⟩ := hc
  have htrace : (raw, result.2) :: trace = out.1.reverseTrace := by
    have hp' : frame.reverseTrace = trace := prev.2.symm
    rw [← hp']
    exact next.2
  rw [specification] at ho
  cases hq : parseQuery n κ request with
  | none =>
      rw [hq, PMF.mem_support_pure_iff] at ho
      subst out
      simp [saved, NativeCode.frame] at htrace
  | some query =>
      rw [hq, PMF.mem_support_map_iff] at ho
      obtain ⟨response, _, rfl⟩ := ho
      simp only [packAnswer, saved, NativeCode.frame, historyAfter] at htrace
      cases hl : table.lookup query with
      | some value => simp [hl] at htrace
      | none =>
          cases hm : terminalMessage initial terminal table query with
          | none => simp [hl, hm] at htrace
          | some blocks =>
              simp only [hl, hm, List.cons.injEq, Prod.mk.injEq] at htrace
              have hs' : frame.state = state := prev.1.symm
              rw [hs', htrace.1.1, bitOracle_request, PMF.mem_support_map_iff] at hresult
              obtain ⟨answer, ha', rfl⟩ := hresult
              refine ⟨query, blocks, rfl, hl, hm, answer, ha', prev, rfl, ?_⟩
              change (raw, answer.2.toList) :: frame.reverseTrace = _
              rw [htrace.1.1, show frame.reverseTrace = trace from prev.2.symm]

theorem canInvoke_iff :
    CanInvoke initial terminal backend (roundLimit n κ table.length)
        (beginRound (saved state trace table) request) ↔
      ∃ query blocks, parseQuery n κ request = some query ∧ table.lookup query = none ∧
        terminalMessage initial terminal table query = some blocks := by
  constructor
  · rintro ⟨elapsed, he, before, hb, after, ha, hc⟩
    obtain ⟨query, blocks, hq, hl, hm, _⟩ :=
      invocation_packet initial terminal backend state trace table request elapsed
        he before after hb ha hc
    exact ⟨query, blocks, hq, hl, hm⟩
  · rintro ⟨query, blocks, hq, hl, hm⟩
    obtain ⟨out, ho⟩ := (TimedExecution.eval (step initial terminal backend)
      (roundLimit n κ table.length) (beginRound (saved state trace table) request)).support_nonempty
    apply invoked_of_longer initial terminal backend _ _ out ho
    rw [round_settles initial terminal backend state trace table request _ le_rfl, specification,
      hq, PMF.mem_support_map_iff] at ho
    obtain ⟨pair, hs, rfl⟩ := ho
    rw [PMF.mem_support_map_iff] at hs
    obtain ⟨result, _, rfl⟩ := hs
    simp [frameOf, beginRound, saved, NativeCode.frame, asControl, packAnswer, historyAfter, hl, hm]

end Foundation.Hash.Native.SimulatorIdealService
