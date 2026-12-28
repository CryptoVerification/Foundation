module

public import Foundation.Hash.Native.Simulator.IdealMiss
public import Foundation.Hash.Native.Simulator.IdealValidation

/-!
# A total response service for ideal calls

One total response service. The only runtime inputs are the saved
physical frame and the raw request. The table, parsed query and reference
oracle equation occur on the specification side of the theorems.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}

def afterLookupLimit (n κ count : Nat) : Nat :=
  lookupLimit n κ count + (missLimit n κ count + (2 * n + 2) + 1)

/-- The bound depends on the number of stored records and public widths
alone. Oversized packets are rejected after inspecting the sentinel. -/
def roundLimit (n κ count : Nat) : Nat := validationTime n κ + afterLookupLimit n κ count

/-- Retained history is a reverse trace of actual ideal calls. Only an
uncached successfully reconstructed message contributes a new pair. -/
def historyAfter (initial : Bits n) (terminal : Bits κ) (trace : History)
    (table : Table n κ) (query : Key n κ) (value : Bits n) : History :=
  match table.lookup query with
  | some _ => trace
  | none => match terminalMessage initial terminal table query with
    | some blocks => (hashRequest blocks, value.toList) :: trace
    | none => trace

def packAnswer (initial : Bits n) (terminal : Bits κ) (trace : History)
    (table : Table n κ) (query : Key n κ) (result : (Table n κ × State) × Bits n) :
    Configuration State × List Bool :=
  (saved result.1.2 (historyAfter initial terminal trace table query result.2) result.1.1,
    result.2.toList)

def asControl (response : Configuration State × List Bool) : Control State :=
  .returned response.1 response.2

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (state : State) (trace : History) (table : Table n κ)

/-- The reference distribution includes the updated physical storage,
private ideal state, exact prior or extended history and raw reply together. -/
noncomputable def specification (request : List Bool) : PMF (Configuration State × List Bool) :=
  match parseQuery n κ request with
  | none => PMF.pure (saved state trace table, [])
  | some query => (compressionSimulator ideal initial terminal (table, state) query).map
      (packAnswer initial terminal trace table query)

theorem specification_typed (query : Key n κ) :
    specification initial terminal ideal state trace table (rawQuery query) =
      (compressionSimulator ideal initial terminal (table, state) query).map
        (packAnswer initial terminal trace table query) := by
  rw [specification, parse_rawQuery]

theorem specification_bound (request : List Bool) (response : Configuration State × List Bool)
    (hs : response ∈ (specification initial terminal ideal state trace table request).support) :
    response.2.length ≤ n := by
  rw [specification] at hs
  split at hs
  · rw [PMF.mem_support_pure_iff] at hs
    subst response
    simp
  · rw [PMF.mem_support_map_iff] at hs
    obtain ⟨r, _, rfl⟩ := hs
    simp [packAnswer]

theorem specification_branches (query : Key n κ) :
    (specification initial terminal ideal state trace table (rawQuery query)).map asControl =
      match table.lookup query with
      | some value => PMF.pure (returned state trace table value)
      | none => missLaw ideal state trace table query
        (terminalMessage initial terminal table query) := by
  rw [specification_typed, compressionSimulator_eq]
  cases hl : table.lookup query with
  | some value =>
      simp only [PMF.pure_map, asControl, packAnswer, historyAfter, hl, returned]
  | none =>
      by_cases ht : query.2.1 = true ∧ query.2.2 = terminal
      · cases hp : messagePrefix initial table table.length query.1 with
        | some blocks =>
            simp only [if_pos ht, PMF.map_comp, Function.comp_def, asControl, packAnswer,
              historyAfter, hl, terminalMessage, hp, missLaw, hashLaw, remember, returned]
        | none =>
            simp only [if_pos ht, PMF.map_comp, Function.comp_def, asControl, packAnswer,
              historyAfter, hl, terminalMessage, hp, missLaw, drawLaw]
            rfl
      · simp only [if_neg ht, PMF.map_comp, Function.comp_def, asControl, packAnswer,
          historyAfter, hl, terminalMessage, missLaw, drawLaw]
        rfl

theorem lookup_settles (query : Key n κ) :
    Settles (step initial terminal ideal) (afterLookupLimit n κ table.length)
      (.run .lookup (NativeCode.frame state trace (SimulatorLookup.scanStart table query [] [])))
      ((specification initial terminal ideal state trace table
          (rawQuery query)).map asControl) := by
  rw [specification_branches]
  cases hl : table.lookup query with
  | some value =>
      obtain ⟨time, pc, hb, hr⟩ := lookup_hit (bitOracle ideal) state trace query table value hl
      have post := export_settles initial terminal ideal state trace table
        (none :: (compressionPacket query).reverse.map some) value
      have exit : handoff .lookup (NativeCode.frame state trace
          { pc := pc, inputTape :=
            { Tape.ofBits (SimulatorLookup.tableBits table) with left := [none] },
            outputTape := FixedWidthCopy.frontier
              (none :: (compressionPacket query).reverse.map some)
              (value.toList.map some ++ [none]), halted := true }) =
          emitStart state trace (Tape.ofBits (SimulatorLookup.tableBits table))
            (FixedWidthCopy.frontier (none :: (compressionPacket query).reverse.map some)
              (value.toList.map some ++ [none])) := by
        cases SimulatorLookup.tableBits table <;> rfl
      rw [← exit] at post
      exact (segment_pure initial terminal ideal .lookup hr rfl post).mono
        (by unfold afterLookupLimit; omega)
  | none =>
      obtain ⟨time, pc, hb, hr⟩ := lookup_miss (bitOracle ideal) state trace query table hl
      have post := miss_settles initial terminal ideal state trace table query
      have exit : handoff .lookup (NativeCode.frame state trace
          { SimulatorFresh.startAtFlag query table [] with pc := pc, halted := true }) =
          .run .guard (NativeCode.frame state trace
            (SimulatorFresh.startAtFlag query table [])) := by
        simp only [handoff, NativeCode.frame, SimulatorFresh.startAtFlag, SimulatorFresh.start,
          if_neg (key_head query)]
      rw [← exit] at post
      exact (segment_pure initial terminal ideal .lookup hr rfl post).mono
        (by unfold afterLookupLimit; omega)

theorem round_settles (request : List Bool) :
    Settles (step initial terminal ideal) (roundLimit n κ table.length)
      (beginRound (saved state trace table) request)
      ((specification initial terminal ideal state trace table request).map asControl) := by
  cases h : parseQuery n κ request with
  | some query =>
      rw [← parseQuery_sound h]
      exact Settles.pre (validated_run initial terminal ideal state trace table query)
        (lookup_settles initial terminal ideal state trace table query)
  | none =>
      rw [specification, h]
      simp only [PMF.pure_map]
      exact (malformed_settles initial terminal ideal (saved state trace table) request h).mono
        (by unfold roundLimit validationTime; omega)

/-- Exact physical behavior on all correctly encoded raw requests. -/
theorem round_typed (query : Key n κ) (horizon : Nat) (h : roundLimit n κ table.length ≤ horizon) :
    TimedExecution.eval (step initial terminal ideal) horizon
      (beginRound (saved state trace table) (rawQuery query)) =
      (compressionSimulator ideal initial terminal (table, state) query).map
        (asControl ∘ packAnswer initial terminal trace table query) := by
  rw [round_settles initial terminal ideal state trace table (rawQuery query) horizon h,
    specification_typed, PMF.map_comp]

/-- The first ready frame, including external history, has the same
distribution as the reference oracle, with immediate rejection on invalid
packets. The analysis horizon is only an upper bound on this stopping time. -/
theorem stopped_law (request : List Bool) :
    (runToBoundary (step initial terminal ideal) boundary (roundLimit n κ table.length)
      (beginRound (saved state trace table) request)).map Prod.fst =
      (specification initial terminal ideal state trace table request).map asControl := by
  let P := TimedExecution.Procedure.ofFixed (step initial terminal ideal)
    (fun _ : Unit => beginRound (saved state trace table) request)
    (fun _ => asControl) (fun _ => specification initial terminal ideal state trace table request)
    (fun _ => roundLimit n κ table.length)
    (fun _ => round_settles initial terminal ideal state trace table request _ le_rfl)
  exact P.stopped_frames () boundary (fun _ _ => rfl) (absorbing initial terminal ideal)

theorem stopped_typed (query : Key n κ) :
    (runToBoundary (step initial terminal ideal) boundary (roundLimit n κ table.length)
      (beginRound (saved state trace table) (rawQuery query))).map Prod.fst =
      (compressionSimulator ideal initial terminal (table, state) query).map
        (asControl ∘ packAnswer initial terminal trace table query) := by
  rw [stopped_law, specification_typed, PMF.map_comp]

theorem stopped_support (query : Key n κ) (result : Control State × Nat)
    (h : result ∈ (runToBoundary (step initial terminal ideal) boundary
        (roundLimit n κ table.length)
      (beginRound (saved state trace table) (rawQuery query))).support) :
    result.2 ≤ roundLimit n κ table.length ∧
      ∃ answer ∈ (compressionSimulator ideal initial terminal (table, state) query).support,
        result.1 = asControl (packAnswer initial terminal trace table query answer) := by
  refine ⟨runToBoundary_bounded _ _ _ _ _ h, ?_⟩
  have hf : result.1 ∈ ((runToBoundary (step initial terminal ideal) boundary
      (roundLimit n κ table.length)
      (beginRound (saved state trace table) (rawQuery query))).map Prod.fst).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨result, h, rfl⟩
  rw [stopped_typed, PMF.mem_support_map_iff] at hf
  obtain ⟨answer, ha, he⟩ := hf
  exact ⟨answer, ha, he.symm⟩

end Foundation.Hash.Native.SimulatorIdealService
