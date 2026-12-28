module

public import Foundation.Hash.Native.Simulator.UniformReply
public import Foundation.Oracle.ServiceResources
public import Foundation.Symmetric.SecretPrefixMAC.MergeJoint

/-!
# A single port for secret-prefix MAC queries

The caller uses a single port. A leading bit routes the ordinary hash
and signing packets unchanged, or dispatches a compression request to the
linked controller. The challenger supplies the secret key, signing list and
random oracle. Only the retained simulator table is local to the reduction.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
open SimulatorIdealService (hashRequest rawQuery parseQuery)
open MergeJoint (Table Answer History)

variable {κ n : Nat} {State : Type}

def answerWire (κ n : Nat) : Machine.FiniteBitEncoding (Answer κ n) :=
  (fixedBits κ).list.prod (fixedBits n)

def queryWire : PublicRequest κ n → Buffer
  | .inl (.inl msg) => false :: false :: hashRequest msg
  | .inl (.inr msg) => false :: true :: hashRequest msg
  | .inr key => true :: rawQuery key

def parsePublic (κ n : Nat) : Buffer → Option (PublicRequest κ n)
  | false :: false :: raw => ((fixedBits κ).list.decode raw).map (fun msg => .inl (.inl msg))
  | false :: true :: raw => ((fixedBits κ).list.decode raw).map (fun msg => .inl (.inr msg))
  | true :: raw => (parseQuery n κ raw).map Sum.inr
  | _ => none

@[simp] theorem parse_queryWire (q : PublicRequest κ n) :
    parsePublic κ n (queryWire q) = some q := by
  rcases q with (m|m)|key <;>
    simp [queryWire, parsePublic, SimulatorUniform.decode_blocks]

def wire (κ n : Nat) : Codec (PublicRequest κ n) (Tag n) (Answer κ n) :=
  ⟨queryWire, fun r => r.toList, (answerWire κ n).encode⟩

abbrev Saved (κ n : Nat) (State : Type) := Table κ n × (State × List (Message κ))
abbrev Report (κ n : Nat) (State : Type) := Observation (Saved κ n State) (Request κ) (Tag n)
abbrev Receipt (κ n : Nat) (State : Type) := Reply (Saved κ n State) (Request κ) (Tag n)
abbrev Completed (κ n : Nat) (State : Type) := Finish (Saved κ n State) (Request κ) (Tag n)

/-- A raw service operation carries no program semantics as input.
Its peak measures the live internal storage during a compression call. -/
structure Engine (κ n : Nat) (State : Type) where
  invoke : Table κ n → State → Buffer → PMF (SimulatorUniform.Reply n κ State × Nat)
  peak : Nat → Nat

def tableSize (n κ count : Nat) := (3 * n + 2 * κ + 4) * count + 1

def retained (s : Saved κ n State) := tableSize n κ s.1.length

theorem retained_length (s : Saved κ n State) :
    (SimulatorLookup.tableBits s.1).length = retained s :=
  SimulatorLookup.tableBits_length s.1

def lowReply (engine : Engine κ n State) (s : Saved κ n State)
    (r : SimulatorUniform.Reply n κ State × Nat) : Receipt κ n State :=
  ⟨(r.1.table, r.1.state, s.2.2), r.1.value.toList,
    r.1.calls.map (fun e => (Sum.inl e.1, e.2)), r.2, engine.peak s.1.length⟩

def directReply (s : Saved κ n State) (q : Request κ)
    (r : (State × List (Message κ)) × Tag n) : Receipt κ n State :=
  ⟨(s.1, r.1), r.2.toList, [(q, r.2)], 1, retained s + n + 1⟩

/-- The direct port passes a tagged packet by reference. Its parsing and
evaluation belong to the ordinary MAC challenger. The caller pays for
request construction, transfer, the call and the original response loader. -/
noncomputable def direct (hash : Oracle (Message κ) (Tag n) State) (key : Key κ)
    (s : Saved κ n State) (sign : Bool) (raw : Buffer) : PMF (Receipt κ n State) :=
  let message := ((fixedBits κ).list.decode raw).getD []
  let q := if sign then Sum.inr message else Sum.inl message
  (oracle hash key s.2 q).map (directReply s q)

noncomputable def ports (engine : Engine κ n State)
    (hash : Oracle (Message κ) (Tag n) State) (key : Key κ) :
    Vector → Handler (Saved κ n State) (Request κ) (Tag n)
  | _, s, false :: sign :: raw => direct hash key s sign raw
  | .simulate, s, true :: raw => (engine.invoke s.1 s.2.1 raw).map (lowReply engine s)
  | _, s, _ => PMF.pure ⟨s, [], [], 0, retained s⟩

def encodeHistory (out : History κ n State) : Report κ n State :=
  ⟨(answerWire κ n).encode out.result, (out.saved, out.state), out.rounds.map fun e =>
    ((queryWire e.1.1, e.1.2.toList), e.2)⟩

def readCompiled (out : Report κ n State) :
    Option (Outcome (Request κ) (Tag n) (Answer κ n) (State × List (Message κ))) :=
  ((answerWire κ n).decode out.answer).map fun a => ⟨a, out.state.2, out.calls⟩

@[simp] theorem readCompiled_encodeHistory (out : History κ n State) :
    readCompiled (encodeHistory out) = some (MergeJoint.compiledView out) := by
  simp only [readCompiled, encodeHistory, Machine.FiniteBitEncoding.decode_encode,
    Option.map_some, ServiceCompiler.Observation.calls, List.flatMap_map]
  rfl

def parseRound (κ n : Nat) (e : (Buffer × Buffer) × List (Request κ × Tag n)) :
    Option ((PublicRequest κ n × Tag n) × List (Request κ × Tag n)) := do
  let q ← parsePublic κ n e.1.1
  let a ← (fixedBits n).decode e.1.2
  return ((q, a), e.2)

/-- The encoded observation retains the answer and the two complete histories.
This decoder is only for the proof observer. -/
def readHistory (out : Report κ n State) : Option (History κ n State) := do
  let a ← (answerWire κ n).decode out.answer
  let rounds ← out.rounds.mapM (parseRound κ n)
  return ⟨a, out.state.1, out.state.2, rounds⟩

@[simp] theorem readHistory_encodeHistory (out : History κ n State) :
    readHistory (encodeHistory out) = some out := by
  have aux (rs : List ((PublicRequest κ n × Tag n) × List (Request κ × Tag n))) :
      (rs.map fun e => ((queryWire e.1.1, e.1.2.toList), e.2)).mapM (parseRound κ n) = some rs := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      simp [parseRound, SimulatorUniform.decode_value]
  simp [readHistory, encodeHistory, aux, Machine.FiniteBitEncoding.decode_encode]

variable (hash : Oracle (Message κ) (Tag n) State) (key : Key κ)
  (initial : Bits n) (terminal : Bits κ)

noncomputable def specification :
    ServiceCompiler.Interface (PublicRequest κ n) (Tag n) (Saved κ n State) (Request κ) (Tag n) :=
  fun s q => ((mergeProcedure initial terminal s.1 q).run (oracle hash key) s.2).map
    (fun r => ((r.result.1, r.state), r.result.2, r.trace))

theorem reference_history (p : PublicAttack κ n) (table : Table κ n)
    (state : State) (signed : List (Message κ)) :
    reference (wire κ n) (specification hash key initial terminal) p (table, state, signed) =
      (MergeJoint.history hash key initial terminal state signed table p).map encodeHistory := by
  unfold MergeJoint.history
  induction p generalizing table state signed with
  | done a => simp [reference, MergeJoint.run, PMF.pure_map, wire, encodeHistory]
  | coin k ih =>
    simp only [reference, MergeJoint.run, PMF.map_bind, ih]
  | query q k ih =>
    rw [reference, MergeJoint.run, PMF.map_bind]
    simp only [specification, PMF.bind_map, Function.comp_def]
    congr 1
    funext r
    rw [ih r.result.2 r.result.1 r.state.1 r.state.2, PMF.map_comp, PMF.map_comp]
    rfl

end Foundation.Symmetric.SecretPrefixMAC.Whole
