module

public import Foundation.Hash.Native.Simulator.IdealCalls
public import Foundation.Machine.TapeReading

/-!
# Joint observations of the ideal interfaces

Joint observation shared by the ideal windows. These decoders are proof
observations of finished frames. No transition receives a logical table or
recomputes a response.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}

abbrev Call (n κ : Nat) := List (Bits κ) × Bits n

structure Reply (n κ : Nat) (State : Type) where
  table : Table n κ
  state : State
  calls : List (Call n κ)
  value : Bits n

def encodePair (call : Call n κ) : List Bool × List Bool := (hashRequest call.1, call.2.toList)

def decodePair (n κ : Nat) (pair : List Bool × List Bool) : Option (Call n κ) := do
  let request ← (FiniteBitEncoding.list (fixedBits κ)).decode pair.1
  let response ← (fixedBits n).decode pair.2
  pure (request, response)

theorem decode_value (value : Bits n) : (fixedBits n).decode value.toList = some value :=
  (fixedBits n).decode_encode value

theorem decode_blocks (blocks : List (Bits κ)) :
    (FiniteBitEncoding.list (fixedBits κ)).decode (hashRequest blocks) = some blocks :=
  (FiniteBitEncoding.list (fixedBits κ)).decode_encode blocks

@[simp] theorem decode_encode_pair (call : Call n κ) :
    decodePair n κ (encodePair call) = some call := by
  simp [decodePair, encodePair, decode_blocks, decode_value]

def readRecords (n κ : Nat) : Nat → List Bool → Option (Table n κ)
  | 0, _ => none
  | _ + 1, [false] => some []
  | fuel + 1, true :: rest => do
      let (raw, more) ← FiniteBitEncoding.undelimit rest
      let key ← parseQuery n κ (raw ++ [false])
      let value ← (fixedBits n).decode (more.take n)
      let tail ← readRecords n κ fuel (more.drop n)
      pure ((key, value) :: tail)
  | _ + 1, _ => none

theorem readRecords_table (table : Table n κ) (fuel : Nat) (h : table.length < fuel) :
    readRecords n κ fuel (SimulatorLookup.tableBits table) = some table := by
  induction table generalizing fuel with
  | nil => cases fuel <;> simp_all [readRecords]
  | cons pair rest ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have hr : rest.length < fuel := by rw [List.length_cons] at h; omega
          have hk : parseQuery n κ (compressionPacket pair.1 ++ [false]) = some pair.1 :=
            parse_rawQuery pair.1
          rw [SimulatorLookup.tableBits_cons]
          simp [SimulatorLookup.entryBits, List.append_assoc, readRecords, hk,
            decode_value, ih fuel hr]

def readTable (n κ : Nat) (raw : List Bool) : Table n κ :=
  (readRecords n κ raw.length raw).getD []

@[simp] theorem readTable_eq (table : Table n κ) :
    readTable n κ (SimulatorLookup.tableBits table) = table := by
  have h : table.length < (SimulatorLookup.tableBits table).length := by
    rw [SimulatorLookup.tableBits_length]
    nlinarith
  rw [readTable, readRecords_table table _ h]
  rfl

def rawResponse (prior : History) (reply : Reply n κ State) : Configuration State × List Bool :=
  (saved reply.state (reply.calls.reverse.map encodePair ++ prior) reply.table, reply.value.toList)

/-- Observe *only* the physical response and prior trace length. The list
of calls is in execution order. -/
def readReply (n κ : Nat) (prior : History) (response : Configuration State × List Bool) :
    Reply n κ State where
  table := match response.1.control with
    | .running machine => readTable n κ machine.inputTape.bits
    | _ => []
  state := response.1.state
  calls := (response.1.reverseTrace.reverse.drop prior.length).filterMap (decodePair n κ)
  value := ((fixedBits n).decode response.2).getD (fun _ => false)

@[simp] theorem read_rawResponse (prior : History) (reply : Reply n κ State) :
    readReply n κ prior (rawResponse prior reply) = reply := by
  have hp : (prior.reverse ++ reply.calls.map encodePair).drop prior.length =
    reply.calls.map encodePair := by
    simpa only [List.length_reverse] using
      (List.drop_left (l₁ := prior.reverse) (l₂ := reply.calls.map encodePair))
  have calls (xs : List (Call n κ)) : (xs.map encodePair).filterMap (decodePair n κ) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.map_cons, List.filterMap_cons, decode_encode_pair]
        simp only [ih]
  simp only [readReply, rawResponse, saved, NativeCode.frame, Tape.bits_ofBits, readTable_eq,
    List.reverse_append, ← List.map_reverse, List.reverse_reverse, hp, calls, decode_value,
    Option.getD_some]

def callsFor (initial : Bits n) (terminal : Bits κ) (table : Table n κ)
    (query : Key n κ) (value : Bits n) : List (Call n κ) :=
  match table.lookup query with
  | some _ => []
  | none => match terminalMessage initial terminal table query with
    | some blocks => [(blocks, value)]
    | none => []

def replyFor (initial : Bits n) (terminal : Bits κ) (table : Table n κ)
    (query : Key n κ) (result : (Table n κ × State) × Bits n) : Reply n κ State :=
  ⟨result.1.1, result.1.2, callsFor initial terminal table query result.2, result.2⟩

theorem rawResponse_replyFor (initial : Bits n) (terminal : Bits κ) (prior : History)
    (table : Table n κ) (query : Key n κ) (result : (Table n κ × State) × Bits n) :
    rawResponse prior (replyFor initial terminal table query result) =
      packAnswer initial terminal prior table query result := by
  simp only [rawResponse, replyFor, packAnswer, callsFor, historyAfter]
  cases table.lookup query with
  | some => rfl
  | none => cases terminalMessage initial terminal table query <;> rfl

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (table : Table n κ) (state : State) (query : Key n κ)

noncomputable def compressionLaw : PMF (Reply n κ State) :=
  (compressionSimulator ideal initial terminal (table, state) query).map
    (replyFor initial terminal table query)

/-- The first-ready execution, with a reader that observes the actual table,
answer, ideal state and list of internal calls. -/
noncomputable def compressionCosted : PMF (Reply n κ State × Nat) :=
  ((execution initial terminal ideal state [] table (rawQuery query)).costed ()).map fun out =>
    (readReply n κ [] out.1, out.2)

theorem compression_raw (prior : History) :
    specification initial terminal ideal state prior table (rawQuery query) =
      (compressionLaw initial terminal ideal table state query).map (rawResponse prior) := by
  rw [specification_typed, compressionLaw, PMF.map_comp]
  simp only [Function.comp_def, rawResponse_replyFor]

theorem compressionCosted_eq :
    (compressionCosted initial terminal ideal table state query).map Prod.fst =
      compressionLaw initial terminal ideal table state query := by
  have h := (execution initial terminal ideal state [] table (rawQuery query)).correct ()
  change _ = specification initial terminal ideal state [] table (rawQuery query) at h
  rw [compression_raw] at h
  have g := congrArg (PMF.map (readReply n κ [])) h
  simp only [PMF.map_comp, Function.comp_def, read_rawResponse] at g
  rw [compressionCosted, PMF.map_comp]
  exact g.trans (PMF.map_id _)

theorem compression_projection :
    (compressionLaw initial terminal ideal table state query).map
      (fun reply => ((reply.table, reply.state), reply.value)) =
      compressionSimulator ideal initial terminal (table, state) query := by
  rw [compressionLaw, PMF.map_comp]
  exact PMF.map_id _

theorem compression_table (reply : Reply n κ State)
    (h : reply ∈ (compressionLaw initial terminal ideal table state query).support) :
    reply.table = (if (table.lookup query).isSome then table else (query, reply.value) :: table) ∧
      reply.calls = callsFor initial terminal table query reply.value := by
  rw [compressionLaw, PMF.mem_support_map_iff] at h
  obtain ⟨answer, ha, rfl⟩ := h
  refine ⟨?_, rfl⟩
  rw [compressionSimulator_eq] at ha
  cases hl : table.lookup query with
  | some v =>
      rw [hl, PMF.mem_support_pure_iff] at ha
      subst answer
      rfl
  | none =>
      rw [hl] at ha
      by_cases ht : query.2.1 = true ∧ query.2.2 = terminal
      · cases hm : messagePrefix initial table table.length query.1 <;>
          simp only [if_pos ht, hm, PMF.mem_support_map_iff] at ha <;>
          obtain ⟨_, _, rfl⟩ := ha <;> rfl
      · simp only [if_neg ht, PMF.mem_support_map_iff] at ha
        obtain ⟨_, _, rfl⟩ := ha
        rfl

theorem compression_bound (out : Reply n κ State × Nat)
    (h : out ∈ (compressionCosted initial terminal ideal table state query).support) :
    out.2 ≤ roundLimit n κ table.length ∧ out.1.table.length ≤ table.length + 1 ∧
    out.1.calls.length ≤ 1 ∧
    ∀ call ∈ out.1.calls, call.1.length ≤ table.length ∧ call.2 = out.1.value := by
  have hs : out.1 ∈ (compressionLaw initial terminal ideal table state query).support := by
    rw [← compressionCosted_eq, PMF.mem_support_map_iff]
    exact ⟨out, h, rfl⟩
  obtain ⟨ht, hc⟩ := compression_table initial terminal ideal table state query out.1 hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [compressionCosted, PMF.mem_support_map_iff] at h
    obtain ⟨result, hr, rfl⟩ := h
    exact (execution initial terminal ideal state [] table (rawQuery query)).bounded () result hr
  · rw [ht]
    split <;> simp
  · rw [hc, callsFor]
    split
    · simp
    · split <;> simp
  · rw [hc, callsFor]
    intro call hcall
    split at hcall
    · cases hcall
    · split at hcall
      · rename_i blocks hblocks
        rw [List.mem_singleton] at hcall
        subst call
        rw [terminalMessage] at hblocks
        split at hblocks
        · exact ⟨(messagePrefix_sound _ _ _ _ _ hblocks).2, rfl⟩
        · cases hblocks
      · cases hcall

end Foundation.Hash.Native.SimulatorUniform
