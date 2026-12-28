module

public import Foundation.Hash.Native.Simulator.IdealGrowth
public import Foundation.Hash.Native.Simulator.IdealHandler
public import Foundation.Hash.Native.Simulator.IdealHistory

/-!
# Space bounds for the ideal service

End-to-end space guarantees. The public part is unconditional. The
complete bound includes the external capability's state at the two endpoints,
or a supplied bound on the encodings of its possible answers to messages of
at most the current table length. There is no requirement on unrelated calls.
The time of computing that external capability internally is not charged.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}
namespace Resources

def initialExtent (n κ count rawLength prior : Nat) :=
  (3 * n + 2 * κ + 4) * count + 1 + rawLength + prior

def publicLimit (initial : Bits n) (terminal : Bits κ) (count rawLength prior : Nat) :=
  initialExtent n κ count rawLength prior + roundLimit n κ count * growth initial terminal

def completeLimit (initial : Bits n) (terminal : Bits κ) (count rawLength prior external : Nat) :=
  2 * programLimit initial terminal + 1 +
    bitLimit (publicLimit initial terminal count rawLength prior + external)

private theorem table_cells (table : Table n κ) :
    (Tape.ofBits (SimulatorLookup.tableBits table)).cells =
      (3 * n + 2 * κ + 4) * table.length + 1 := by
  rw [← SimulatorLookup.tableBits_length]
  have h := SimulatorReconstruct.table_nonempty table
  cases he : SimulatorLookup.tableBits table with
  | nil => exact False.elim (h he)
  | cons => simp [Tape.ofBits, Tape.cells, Nat.add_comm]

theorem initial_bound {State : Type*} (state : State) (trace : History) (table : Table n κ)
    (request : List Bool) :
    extent (beginRound (saved state trace table) request) ≤
      initialExtent n κ table.length request.length (ControllerExtent.traceExtent trace) := by
  simp only [extent, beginRound, saved, frameOf, remaining, pending, buffer, NativeCode.frame,
    NativePacketComponent.Resources.frameSize, ConfigurationEncoding.pc,
      ControllerExtent.frameExtent,
    ControllerExtent.controlExtent, Machine.ControllerExtent.machine,
      List.length_nil, initialExtent,
    table_cells, show ({} : Tape).cells = 1 by rfl, max_le_iff]
  omega

variable {State : Type} (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (state : State) (trace : History) (table : Table n κ) (request : List Bool)
    (E : FiniteBitEncoding State)

theorem public_peak (elapsed : Nat) (within : elapsed ≤ roundLimit n κ table.length)
    (c : Control State)
    (hs : c ∈ (TimedExecution.eval (step initial terminal ideal) elapsed
      (beginRound (saved state trace table) request)).support) :
    extent c ≤ publicLimit initial terminal table.length request.length
      (ControllerExtent.traceExtent trace) := by
  exact (eval_extent initial terminal ideal elapsed _ _ hs).trans
    (Nat.add_le_add (initial_bound state trace table request) (Nat.mul_le_mul_right _ within))

/-- No size bound on the foreign state is assumed in this theorem. Each
actual input and intermediate frame has a supported finishing response whose
initial and final state encodings suffice to bound all the private storage
on this prefix. -/
theorem peak_with_terminal (elapsed : Nat) (within : elapsed ≤ roundLimit n κ table.length)
    (c : Control State) (hs : c ∈ (TimedExecution.eval (step initial terminal ideal) elapsed
      (beginRound (saved state trace table) request)).support) :
    ∃ response ∈ (specification initial terminal ideal state trace table request).support,
      ((complete E).encode (programs initial terminal, c)).length ≤
        completeLimit initial terminal table.length request.length
          (ControllerExtent.traceExtent trace)
          (max (E.encode state).length (E.encode response.1.state).length) := by
  obtain ⟨out, ho, hc⟩ := intermediate_private initial terminal ideal state trace table
    request elapsed within c hs
  refine ⟨out, ho, ?_⟩
  have hex : (E.encode (frameOf c).state).length ≤
      max (E.encode state).length (E.encode out.1.state).length := by
    rcases hc with ⟨he, _⟩ | ⟨he, _⟩
    · rw [← he]
      exact le_max_left _ _
    · rw [he]
      exact le_max_right _ _
  have hp := public_peak initial terminal ideal state trace table request elapsed within c hs
  rw [complete, FiniteBitEncoding.prod_encode_length, completeLimit]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (programs_length initial terminal)) _)
    (encoding_bound E c _ (hp.trans (Nat.le_add_right _ _)) (hex.trans (Nat.le_add_left _ _)))

theorem possible_state (out : Configuration State × List Bool)
    (h : out ∈ (specification initial terminal ideal state trace table request).support) :
    out.1.state = state ∨
      ∃ blocks : List (Bits κ), blocks.length ≤ table.length ∧
        ∃ answer ∈ (ideal state blocks).support, out.1.state = answer.1 := by
  rw [specification] at h
  split at h
  · rw [PMF.mem_support_pure_iff] at h
    subst out
    exact .inl rfl
  · rename_i query _
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨result, hr, rfl⟩ := h
    change result.1.2 = state ∨ _
    rw [compressionSimulator_eq] at hr
    cases hm : table.lookup query with
    | some value =>
        rw [hm, PMF.mem_support_pure_iff] at hr
        subst result
        exact .inl rfl
    | none =>
        rw [hm] at hr
        by_cases ht : query.2.1 = true ∧ query.2.2 = terminal
        · cases hp : messagePrefix initial table table.length query.1 with
          | some blocks =>
              simp only [if_pos ht, hp, PMF.mem_support_map_iff] at hr
              obtain ⟨answer, ha, rfl⟩ := hr
              exact .inr ⟨blocks, (messagePrefix_sound _ _ _ _ _ hp).2, answer, ha, rfl⟩
          | none =>
              simp only [if_pos ht, hp, PMF.mem_support_map_iff] at hr
              obtain ⟨value, _, rfl⟩ := hr
              exact .inl rfl
        · simp only [if_neg ht, PMF.mem_support_map_iff] at hr
          obtain ⟨value, _, rfl⟩ := hr
          exact .inl rfl

theorem completeLimit_mono (count rawLength prior : Nat) {a b : Nat} (h : a ≤ b) :
    completeLimit initial terminal count rawLength prior a ≤
      completeLimit initial terminal count rawLength prior b := by
  have h' := Nat.add_le_add_left h (publicLimit initial terminal count rawLength prior)
  have hs := Nat.pow_le_pow_left h' 2
  unfold completeLimit bitLimit
  omega

/-- A fully public estimate when the external service has a known bound
on the encoded *post-call state*. No constraint is imposed on its running
time or state changes at other inputs or at other private states. -/
theorem encoded_peak (cap : Nat) (hstate : (E.encode state).length ≤ cap)
    (hcap : ∀ blocks : List (Bits κ), blocks.length ≤ table.length →
      ∀ answer ∈ (ideal state blocks).support, (E.encode answer.1).length ≤ cap)
    (elapsed : Nat) (within : elapsed ≤ roundLimit n κ table.length)
    (c : Control State) (hs : c ∈ (TimedExecution.eval (step initial terminal ideal) elapsed
      (beginRound (saved state trace table) request)).support) :
    ((complete E).encode (programs initial terminal, c)).length ≤
      completeLimit initial terminal table.length request.length
        (ControllerExtent.traceExtent trace) cap := by
  obtain ⟨out, ho, hb⟩ := peak_with_terminal initial terminal ideal state trace table
    request E elapsed within c hs
  refine hb.trans (completeLimit_mono initial terminal _ _ _ (max_le hstate ?_))
  rcases possible_state initial terminal ideal state trace table request out ho with
    he | ⟨blocks, hlen, answer, ha, he⟩
  · rw [he]
    exact hstate
  · rw [he]
    exact hcap blocks hlen answer ha

theorem first_ready (result : Control State × Nat)
    (hs : result ∈ (runToBoundary (step initial terminal ideal) boundary
        (roundLimit n κ table.length)
      (beginRound (saved state trace table) request)).support) :
    result.2 ≤ roundLimit n κ table.length ∧
      ∃ response ∈ (specification initial terminal ideal state trace table request).support,
        result.1 = asControl response ∧ ready result.1 = some response ∧ response.2.length ≤ n := by
  refine ⟨runToBoundary_bounded _ _ _ _ _ hs, ?_⟩
  have h : result.1 ∈ ((runToBoundary (step initial terminal ideal) boundary
      (roundLimit n κ table.length)
      (beginRound (saved state trace table) request)).map Prod.fst).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨result, hs, rfl⟩
  rw [stopped_law, PMF.mem_support_map_iff] at h
  obtain ⟨response, hr, he⟩ := h
  exact ⟨response, hr, he.symm, by rw [← he]; rfl,
    specification_bound initial terminal ideal state trace table request response hr⟩

end Resources
end Foundation.Hash.Native.SimulatorIdealService
