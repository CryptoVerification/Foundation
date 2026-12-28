module

public import Foundation.Oracle.ServicePacketBounds
public import Foundation.Symmetric.SecretPrefixMAC.Service

/-!
# Executing a source caller against the MAC service

Execute a source caller directly against the three public windows.
The only state outside the caller belongs to the challenger. The observer
decodes the actual answer, public queries and replies, retaining the final
world state and the signed-message list for verification.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole.Source

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
open MergeJoint (Answer)

abbrev World (κ n : Nat) (State : Type) :=
  Oracle (Foundation.Hash.WorldInput (Bits κ) (Bits n)) (Tag n) State
abbrev Saved (κ : Nat) (State : Type) := State × List (Message κ)
abbrev Result (κ n : Nat) (State : Type) :=
  Outcome (PublicRequest κ n) (Tag n) (Answer κ n) (Saved κ State)
abbrev Report (κ n : Nat) (State : Type) :=
  ServiceCompiler.Observation (Saved κ State) (PublicRequest κ n) (Tag n)
abbrev Completed (κ n : Nat) (State : Type) :=
  Finish (Saved κ State) (PublicRequest κ n) (Tag n)

variable {κ n : Nat} {State : Type}

def encode (out : Result κ n State) : Report κ n State :=
  ⟨(answerWire κ n).encode out.result, out.state, out.trace.map fun e =>
    ((queryWire e.1, e.2.toList), [e])⟩

def parseStep (κ n : Nat)
    (e : (Buffer × Buffer) × List (PublicRequest κ n × Tag n)) :
    Option (PublicRequest κ n × Tag n) := do
  let q ← parsePublic κ n e.1.1
  let r ← (fixedBits n).decode e.1.2
  if e.2.map (fun pair => (queryWire pair.1, pair.2.toList)) = [e.1] then some (q, r)
  else none

def decode (out : Report κ n State) : Option (Result κ n State) := do
  let a ← (answerWire κ n).decode out.answer
  let trace ← out.rounds.mapM (parseStep κ n)
  return ⟨a, out.state, trace⟩

@[simp] theorem decode_encode (out : Result κ n State) : decode (encode out) = some out := by
  have roundtrip (rs : List (PublicRequest κ n × Tag n)) :
      (rs.map fun e => ((queryWire e.1, e.2.toList), [e])).mapM (parseStep κ n) = some rs := by
    induction rs with
    | nil => rfl
    | cons e rs ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      simp [parseStep, SimulatorUniform.decode_value]
  simp [decode, encode, roundtrip, Machine.FiniteBitEncoding.decode_encode]

@[simp] theorem calls_encode (out : Result κ n State) : (encode out).calls = out.trace := by
  simp [ServiceCompiler.Observation.calls, encode, List.flatMap_map]

variable (world : World κ n State) (key : Key κ)

/-- Parsing and the three oracle operations belong to the challenger.
The source controller pays for transfer, access and response loading. -/
noncomputable def handler : Handler (Saved κ State) (PublicRequest κ n) (Tag n) :=
  fun s raw => match parsePublic κ n raw with
    | none => PMF.pure ⟨s, [], [], 0, 0⟩
    | some q => (publicOracle world key s q).map fun r =>
      ⟨r.1, r.2.toList, [(q, r.2)], 1, n + 1⟩

noncomputable def specification :
    ServiceCompiler.Interface (PublicRequest κ n) (Tag n)
      (Saved κ State) (PublicRequest κ n) (Tag n) :=
  fun s q => (publicOracle world key s q).map fun r => (r.1, r.2, [(q, r.2)])

theorem handler_matches :
    Matches (wire κ n) (handler world key) (specification world key) := by
  intro s q
  simp only [handler, specification, wire, parse_queryWire, PMF.map_comp]
  rfl

theorem reference_run (p : PublicAttack κ n) (s : Saved κ State) :
    reference (wire κ n) (specification world key) p s =
      (p.run (publicOracle world key) s).map encode := by
  induction p generalizing s with
  | done a => simp [reference, Program.run, PMF.pure_map, wire, encode]
  | coin k ih => simp only [reference, Program.run, PMF.map_bind, ih]
  | query q k ih =>
    rw [reference, Program.run, PMF.map_bind]
    simp only [specification, PMF.bind_map, Function.comp_def]
    congr 1
    funext r
    rw [ih r.2 r.1, PMF.map_comp, PMF.map_comp]
    rfl

noncomputable def execution (code : Code) (input : Buffer) (fuel : Nat) (state : State) :
    PMF (Option (Completed κ n State)) :=
  execute code (fun _ => 0) (handler world key) fuel (.initial () input) (state, [])

noncomputable def observed (code : Code) (input : Buffer) (fuel : Nat) (state : State) :
    PMF (Option (Result κ n State)) :=
  ((execution world key code input fuel state).map ServiceCompiler.read).map
    (fun report => report.bind decode)

variable {code : Code} {input : Buffer} {fuel room : Nat} {p : PublicAttack κ n}
  (impl : Implements (wire κ n) code room fuel (.initial () input) p)

include impl in
theorem read_eq (state : State) :
    (execution world key code input fuel state).map ServiceCompiler.read =
      ((p.run (publicOracle world key) (state, [])).map encode).map some := by
  rw [execution, impl.law _ (handler_matches world key), reference_run]

include impl in
theorem run_eq (state : State) :
    observed world key code input fuel state =
      (p.run (publicOracle world key) (state, [])).map some := by
  rw [observed, read_eq world key impl, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, Option.bind_some, decode_encode]

/-- The source never invokes the simulator. Each access uses exactly one
public operation. The frame holds the entire tagged request before access. -/
def limits (κ n room : Nat) : Limits (PublicRequest κ n) (Tag n) where
  time := 1
  peak := n + 1
  calls := 1
  entry e := 1 + (queryWire e.1).length + e.2.toList.length
  traffic := 1 + room + n

def localBounds (room : Nat) :
    LocalBounds (wire κ n) (handler world key) (fun _ => 0) (limits κ n room) room where
  inv _ _ := True
  idle _ _ _ := trivial
  retained _ _ _ := Nat.zero_le _
  access := by
    intro t s _ code c m q ok ready reply hr
    have hq : (queryWire q).length ≤ room := (packet_length ready).trans ok
    simp only [handler, wire, parse_queryWire, PMF.mem_support_map_iff] at hr
    obtain ⟨r, _, rfl⟩ := hr
    refine ⟨trivial, le_rfl, le_rfl, le_rfl, ?_, r.2, rfl⟩
    simp [traffic, limits, hq]

include impl in
theorem resources (state : State) (result)
    (h : result ∈ (execution world key code input fuel state).support) :
    ∃ f, result = some f ∧ Within (limits κ n room) room fuel f :=
  impl.resources (localBounds world key room) (state, []) trivial result h

include impl in
theorem full_execution (state : State) (result)
    (h : result ∈ (execution world key code input fuel state).support) :
    ∃ f, result = some f ∧ Within (limits κ n room) room fuel f ∧
      ∃ out ∈ (p.run (publicOracle world key) (state, [])).support,
        decode f.toObservation = some out ∧ f.calls = out.trace ∧ f.answer.length ≤ room := by
  obtain ⟨f, rfl, hf⟩ := resources world key impl state result h
  have hs : some f.toObservation ∈
      ((execution world key code input fuel state).map ServiceCompiler.read).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨some f, h, rfl⟩
  rw [read_eq world key impl, PMF.map_comp, PMF.mem_support_map_iff] at hs
  obtain ⟨out, ho, eq⟩ := hs
  have he : f.toObservation = encode out := (Option.some.inj eq).symm
  refine ⟨f, rfl, hf, out, ho, ?_, ?_, ?_⟩
  · rw [he, decode_encode]
  · rw [he, calls_encode]
  · rw [he]
    exact impl.answer_length _ _ _ ho

/-- Key generation and the final verification belong to the challenger.
They use exactly the state left by the caller. A missing or malformed
submission is rejected. -/
noncomputable def game (state : State) (messageLimit : Nat) (code : Code)
    (input : Buffer) (fuel : Nat) : PMF Bool :=
  (keygen κ).bind fun k =>
    (observed world k code input fuel state).bind fun
      | none => PMF.pure false
      | some out =>
        (verify (Program.adaptOracle Sum.inl id world) k out.state.1 out.result.1 out.result.2).map
          fun answer => answer.2 && decide (out.result.1 ∉ out.state.2) &&
            decide (out.result.1.length ≤ messageLimit)

include impl in
theorem game_eq (state : State) (messageLimit : Nat) :
    game world state messageLimit code input fuel = publicGame world state messageLimit p := by
  rw [game, publicGame]
  congr 1
  funext k
  rw [run_eq world k impl, PMF.bind_map]
  rfl

include impl in
theorem constructed_eq (initial : Bits n) (terminal : Bits κ) (messageLimit : Nat) :
    game (Foundation.Hash.realWorld initial terminal) [] messageLimit code input fuel =
      publicConstructedGame initial terminal messageLimit p :=
  game_eq (Foundation.Hash.realWorld initial terminal) impl [] messageLimit

end Foundation.Symmetric.SecretPrefixMAC.Whole.Source
