module

public import Foundation.Hash.Native.Simulator.IdealService
public import Foundation.Hash.Native.Simulator.IdealStorage

/-!
# How ideal calls extend the execution history

A capability call is the only transition which can change private
state or history. Every supported prefix extends to an actual response.
Together these properties bound the entire execution by its endpoint states
without imposing a growth axiom on arbitrary calls to the ideal oracle.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}
open Resources

def SamePrivate (left right : Configuration State) : Prop :=
  left.state = right.state ∧ left.reverseTrace = right.reverseTrace

def Advances (left right : Configuration State) : Prop :=
  SamePrivate left right ∨ left.reverseTrace.length < right.reverseTrace.length

theorem Advances.trans {first middle last : Configuration State}
    (h : Advances first middle) (g : Advances middle last) : Advances first last := by
  rcases h with ⟨hs, ht⟩ | h
  · rcases g with ⟨gs, gt⟩ | g
    · exact .inl ⟨hs.trans gs, ht.trans gt⟩
    · exact .inr (ht.symm ▸ g)
  · rcases g with ⟨_, gt⟩ | g
    · exact .inr (gt ▸ h)
    · exact .inr (h.trans g)

private theorem move_private (action : Action) (state : State) (trace : History)
    (input output : Tape) (raw stack : List Bool) :
    SamePrivate (frameOf (.move action state trace input output raw stack))
      (frameOf (moveStep n κ action state trace input output raw stack)) := by
  cases action <;> simp only [moveStep] <;> split
  all_goals try split
  all_goals first | exact ⟨rfl, rfl⟩ | cases ‹Destination› <;> exact ⟨rfl, rfl⟩

private theorem handoff_private (segment : Segment) (frame : Configuration State) :
    SamePrivate frame (frameOf (handoff segment frame)) := by
  rcases frame with ⟨state, control, trace⟩
  cases control with
  | running machine =>
      cases segment <;> simp only [handoff] <;> try split
      all_goals exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

private theorem validate_private (frame : Configuration State)
    (raw reversed : List Bool) (k : Nat) :
    SamePrivate frame (frameOf (validateStep frame raw reversed k)) := by
  rcases frame with ⟨state, control, trace⟩
  unfold validateStep
  split
  · exact ⟨rfl, rfl⟩
  · cases control <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A witnessed capability invocation, including the exact raw request and
the new loading frame of the interactive interpreter. -/
def Invocation (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (before after : Control State) : Prop :=
  ∃ segment frame machine request answer,
    before = .run segment frame ∧ Reification.terminal frame.control = false ∧
    Reification.action (image initial terminal segment) frame.control =
      .oracleCall machine request ∧
    answer ∈ (bitOracle ideal frame.state request).support ∧
    after = .run segment ⟨answer.1, .loading machine answer.2 {},
      (request, answer.2) :: frame.reverseTrace⟩

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)

theorem step_account (before after : Control State)
    (h : after ∈ (step initial terminal ideal before).support) :
    SamePrivate (frameOf before) (frameOf after) ∨
      Invocation initial terminal ideal before after := by
  cases before with
  | run segment frame =>
      rw [step] at h
      split at h
      · rw [PMF.mem_support_pure_iff] at h
        subst after
        exact .inl (handoff_private segment frame)
      · rename_i ha
        rw [PMF.mem_support_map_iff] at h
        obtain ⟨out, hs, rfl⟩ := h
        rw [Reification.timedStep, if_neg ha, Reification.perform] at hs
        cases hv : Reification.action (image initial terminal segment) frame.control with
        | deterministic target =>
            rw [hv, PMF.mem_support_pure_iff] at hs
            subst out
            exact .inl ⟨rfl, rfl⟩
        | random zero one =>
            rw [hv, PMF.mem_support_map_iff] at hs
            obtain ⟨bit, _, rfl⟩ := hs
            exact .inl ⟨rfl, rfl⟩
        | oracleCall machine request =>
            rw [hv, PMF.mem_support_map_iff] at hs
            obtain ⟨answer, hanswer, rfl⟩ := hs
            exact .inr ⟨segment, frame, machine, request, answer, rfl, by simpa using
              ha, hv, hanswer, rfl⟩
  | start frame raw =>
      rw [step, PMF.mem_support_pure_iff] at h
      subst after
      exact .inl ⟨rfl, rfl⟩
  | returned frame packet =>
      rw [step, PMF.mem_support_pure_iff] at h
      subst after
      exact .inl ⟨rfl, rfl⟩
  | validate frame raw stack k =>
      rw [step, PMF.mem_support_pure_iff] at h
      subst after
      exact .inl (validate_private frame raw stack k)
  | move action state trace input output raw stack =>
      rw [step, PMF.mem_support_pure_iff] at h
      subst after
      exact .inl (move_private _ _ _ _ _ _ _)

theorem invocation_iff (before after : Control State)
    (h : after ∈ (step initial terminal ideal before).support) :
    Invocation initial terminal ideal before after ↔
      (frameOf after).reverseTrace.length = (frameOf before).reverseTrace.length + 1 := by
  constructor
  · rintro ⟨_, _, _, _, _, rfl, _, _, _, rfl⟩
    rfl
  · intro ht
    rcases step_account initial terminal ideal before after h with ⟨_, he⟩ | hc
    · rw [he] at ht
      omega
    · exact hc

theorem eval_advances (elapsed : Nat) (start finish : Control State)
    (h : finish ∈ (TimedExecution.eval (step initial terminal ideal) elapsed start).support) :
    Advances (frameOf start) (frameOf finish) := by
  induction elapsed generalizing start with
  | zero =>
      rw [TimedExecution.eval, PMF.mem_support_pure_iff] at h
      subst finish
      exact .inl ⟨rfl, rfl⟩
  | succ elapsed ih =>
      rw [TimedExecution.eval, PMF.mem_support_bind_iff] at h
      obtain ⟨mid, hm, hf⟩ := h
      apply Advances.trans _ (ih mid hf)
      rcases step_account initial terminal ideal start mid hm with hs | hc
      · exact .inl hs
      · exact .inr (by rw [(invocation_iff initial terminal ideal start mid hm).mp hc]; omega)

section Endpoints
variable {Backend : Type} (backend : Ideal n κ Backend)
    (state : Backend) (trace : History) (table : Table n κ) (request : List Bool)

theorem specification_calls (response : Configuration Backend × List Bool)
    (h : response ∈ (specification initial terminal backend state trace table request).support) :
    response.1.reverseTrace.length ≤ trace.length + 1 := by
  rw [specification] at h
  split at h
  · rw [PMF.mem_support_pure_iff] at h
    subst response
    exact Nat.le_succ _
  · rw [PMF.mem_support_map_iff] at h
    obtain ⟨answer, _, rfl⟩ := h
    simp only [packAnswer, saved, NativeCode.frame, historyAfter]
    split
    · exact Nat.le_succ _
    · split
      · exact le_rfl
      · exact Nat.le_succ _

theorem intermediate_private (elapsed : Nat) (within : elapsed ≤ roundLimit n κ table.length)
    (current : Control Backend)
    (hs : current ∈ (TimedExecution.eval (step initial terminal backend) elapsed
      (beginRound (saved state trace table) request)).support) :
    ∃ response ∈ (specification initial terminal backend state trace table request).support,
      SamePrivate (saved state trace table) (frameOf current) ∨
        SamePrivate (frameOf current) response.1 := by
  obtain ⟨final, hf⟩ := (TimedExecution.eval (step initial terminal backend)
    (roundLimit n κ table.length - elapsed) current).support_nonempty
  have hpre : Advances (saved state trace table) (frameOf current) :=
    eval_advances initial terminal backend _ _ _ hs
  have hpost := eval_advances initial terminal backend _ _ _ hf
  have h : final ∈ (TimedExecution.eval (step initial terminal backend)
    (roundLimit n κ table.length)
      (beginRound (saved state trace table) request)).support := by
    rw [show roundLimit n κ table.length = elapsed +
      (roundLimit n κ table.length - elapsed) by omega,
      eval_add, PMF.mem_support_bind_iff]
    exact ⟨current, hs, hf⟩
  rw [round_settles initial terminal backend state trace table request _ le_rfl,
    PMF.mem_support_map_iff] at h
  obtain ⟨response, hr, rfl⟩ := h
  refine ⟨response, hr, ?_⟩
  rcases hpre with hp | hp
  · exact .inl hp
  rcases hpost with hf | hf
  · exact .inr hf
  change trace.length < (frameOf current).reverseTrace.length at hp
  change (frameOf current).reverseTrace.length < response.1.reverseTrace.length at hf
  have hc := specification_calls initial terminal backend state trace table request response hr
  omega
end Endpoints

end Foundation.Hash.Native.SimulatorIdealService
