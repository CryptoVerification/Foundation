module

public import Foundation.Hash.Native.Simulator.LookupDispatch
public import Foundation.Hash.Native.Simulator.TerminalGuardLayout

/-!
# Table lookup in the ideal service

The actual lookup chooses a restored cached response or a restored
miss at the flag. The latter halts *before* drawing any random bits.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}
open SimulatorLookupDispatch

def missBody : Code := SimulatorFreshAfterLookup.codeWithBody [.native .halt]
def lookupProgram (n κ : Nat) : Code :=
  HaltReturn.hostWithReturns (SimulatorLookup.lookupCode n κ)
    (CodeRelocation.host (hitBody n) missBody) (returnAt n κ)

theorem lookupProgram_native (n κ : Nat) :
    ∀ op ∈ lookupProgram n κ, ∃ native, op = .native native := by
  apply CodeRelocation.host_native
  · exact HaltReturn.returnPrefix_native _ _ (SimulatorLookup.lookupCode_native n κ)
  · exact CodeRelocation.host_native _ _ (hitBody_native n)
      (SimulatorFreshAfterLookup.codeWithBody_native _ (by
        intro op hm
        exact ⟨_, by simpa using hm⟩))

theorem lookupProgram_length (n κ : Nat) : (lookupProgram n κ).length = 11 * n + 2 * κ + 94 := by
  simp [lookupProgram, HaltReturn.hostWithReturns, CodeRelocation.code_length, hitBody_length,
    SimulatorLookup.lookupCode_length, missBody, SimulatorFreshAfterLookup.codeWithBody_length]
  omega

def lookupLimit (n κ count : Nat) : Nat :=
  count * (15 * n + 12 * κ + 26) + 13 * n + 7 * κ + 27

theorem lookup_hit (oracle : BitOracle State) (state : State) (trace : History)
    (query : Key n κ) (table : Table n κ) (value : Bits n) (hit : table.lookup query = some value) :
    ∃ time pc, time ≤ lookupLimit n κ table.length ∧
      TimedExecution.eval (Reification.timedStep (lookupProgram n κ) oracle) time
        (NativeCode.frame state trace (SimulatorLookup.scanStart table query [] [])) =
      PMF.pure (NativeCode.frame state trace
        { pc := pc, inputTape :=
          { Tape.ofBits (SimulatorLookup.tableBits table) with left := [none] },
          outputTape := FixedWidthCopy.frontier (none :: (compressionPacket query).reverse.map some)
            (value.toList.map some ++ [none]), halted := true }) := by
  have h := SimulatorLookup.lookup_return_targets (CodeRelocation.host (hitBody n) missBody)
    (returnAt n κ) oracle state trace query table [] []
  rw [SimulatorLookup.lookupFinish_pc, hit] at h
  have distinct : SimulatorLookup.copyPc n κ + 7 * n ≠
      SimulatorLookup.missingPc n κ + (n + κ + 1) + 2 := by
    unfold SimulatorLookup.missingPc
    omega
  have first : TimedExecution.eval (Reification.timedStep (lookupProgram n κ) oracle)
      (SimulatorLookup.lookupSteps query table)
      (NativeCode.frame state trace (SimulatorLookup.scanStart table query [] [])) =
      PMF.pure (CodeRelocation.frame (SimulatorLookup.lookupCode n κ).length
        (NativeCode.frame state trace ((SimulatorLookup.lookupFinish query table
              [] []).resumeAt 0))) := by
    simpa [lookupProgram, returnAt, distinct, NativeCode.frame, CodeRelocation.frame,
      CodeRelocation.control, Configuration.resumeAt, Configuration.rebasePc] using h
  refine ⟨SimulatorLookup.lookupSteps query table +
    (SimulatorLookupRestore.rewindSteps query table + (n + 3 + Bool.toNat true)),
    (SimulatorLookup.lookupCode n κ).length + (5 + (n + 3)), ?_, ?_⟩
  · have hb := SimulatorLookupRestore.steps_le query table
    unfold SimulatorLookupRestore.steps at hb
    simp only [lookupLimit, Bool.toNat_true]
    omega
  rw [TimedExecution.eval_add, first, PMF.pure_bind, SimulatorLookup.lookupRewind_entry,
    lookupProgram, HaltReturn.body_eval_with_targets, hitBody, CodeRelocation.host_assoc,
    TimedExecution.eval_add, SimulatorLookupRestore.body_rewind_run, PMF.pure_bind]
  have placed := CodeRelocation.eval (NativeCode.subroutinePrefix rewindBitstring)
    (CodeRelocation.host (SimulatorLookupHitResponse.body n) missBody)
    oracle (n + 3 + Bool.toNat true)
    (NativeCode.frame state trace (SimulatorLookupRestore.afterRewind query table []))
  change TimedExecution.eval _ (n + 3 + Bool.toNat true) (CodeRelocation.frame 5 _) = _ at placed
  rw [placed]
  have last := SimulatorLookupRestoredHit.body_stage_run_with_tail
    (missBody.map (CodeRelocation.instruction (SimulatorLookupHitResponse.body n).length))
    oracle state trace query table [] value hit true
  change TimedExecution.eval (Reification.timedStep
    (CodeRelocation.host (SimulatorLookupHitResponse.body n) missBody) oracle) _ _ = _ at last
  rw [last, PMF.pure_map, PMF.pure_map]
  simp only [SimulatorLookupRestoredHit.bodyFinish, SimulatorLookupRestore.afterRewind,
    Configuration.resumeAt, SimulatorLookup.lookupRewind_table, List.append_nil]
  rfl

theorem lookup_miss (oracle : BitOracle State) (state : State) (trace : History)
    (query : Key n κ) (table : Table n κ) (miss : table.lookup query = none) :
    ∃ time pc, time ≤ lookupLimit n κ table.length ∧
      TimedExecution.eval (Reification.timedStep (lookupProgram n κ) oracle) time
        (NativeCode.frame state trace (SimulatorLookup.scanStart table query [] [])) =
      PMF.pure (NativeCode.frame state trace
        { SimulatorFresh.startAtFlag query table [] with pc := pc, halted := true }) := by
  have h := SimulatorLookup.lookup_return_targets (CodeRelocation.host (hitBody n) missBody)
    (returnAt n κ) oracle state trace query table [] []
  rw [SimulatorLookup.lookupFinish_pc, miss] at h
  have first : TimedExecution.eval (Reification.timedStep (lookupProgram n κ) oracle)
      (SimulatorLookup.lookupSteps query table)
      (NativeCode.frame state trace (SimulatorLookup.scanStart table query [] [])) =
      PMF.pure (CodeRelocation.frame (SimulatorLookup.lookupCode n κ).length
        (CodeRelocation.frame (hitBody n).length
          (NativeCode.frame state trace (SimulatorFreshAfterLookup.start query table [])))) := by
    simpa [lookupProgram, returnAt, SimulatorFreshAfterLookup.start, NativeCode.frame,
      CodeRelocation.frame,
      CodeRelocation.control, Configuration.resumeAt, Configuration.rebasePc] using h
  refine ⟨SimulatorLookup.lookupSteps query table +
    (SimulatorFreshAfterLookup.rewindSteps table + 1 + 1),
    (SimulatorLookup.lookupCode n κ).length + ((hitBody n).length + (5 + 1)), ?_, ?_⟩
  · have hb := SimulatorLookup.lookupSteps_le query table
    rw [SimulatorLookup.lookupBudget_eq] at hb
    rw [SimulatorFreshAfterLookup.rewindSteps,
      SimulatorReconstruct.table_payload_length, lookupLimit]
    nlinarith
  rw [TimedExecution.eval_add, first, PMF.pure_bind, lookupProgram,
    HaltReturn.body_eval_with_targets,
    CodeRelocation.eval, missBody, SimulatorFreshAfterLookup.withBody_run _ oracle state
      trace query table [] miss,
    native_halt oracle state trace _ (SimulatorFresh.startAtFlag query table []) rfl rfl,
    PMF.pure_map, PMF.pure_map, PMF.pure_map]
  rfl

end Foundation.Hash.Native.SimulatorIdealService
