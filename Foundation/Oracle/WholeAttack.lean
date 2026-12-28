module

public import Foundation.Oracle.Query.Security
public import Foundation.Oracle.WholeRuntime

/-!
# A complete caller runtime for typed oracle experiments

Full attack runtime for the typed oracle goals. A single finite interactive
code implements the family, and its complete observable distribution matches
the typed experiment, including the transcript and final oracle state.
The time bound counts the whole interactive machine execution.
-/

@[expose] public section

namespace CryptoOracle

open Foundation.Probability Machine
open scoped ENNReal

universe u v

variable {Request Response State RightState : Type u}

/-- Finite encodings of public inputs and oracle messages. Decoding and
encoding at the oracle boundary are challenger operations. Local transfer,
decision making and message construction are interactive machine operations. -/
structure WholeInterface (P : Protocol Request Response State RightState) where
  instanceEncoding : ∀ n, FiniteBitEncoding (P.Instance n)
  requestEncoding : FiniteBitEncoding Request
  responseEncoding : FiniteBitEncoding Response
  fallbackRequest : Request

namespace WholeInterface

variable {P : Protocol Request Response State RightState}

def input (J : WholeInterface P) (n : Nat) (I : P.Instance n) : List Bool :=
  encodeSecurityParameter n ++ frame ((J.instanceEncoding n).encode I)

noncomputable def bitOracle {RuntimeState : Type u} (J : WholeInterface P)
    (oracle : Oracle Request Response RuntimeState) : Interactive.BitOracle RuntimeState :=
  fun state bits =>
    (oracle state ((J.requestEncoding.decode bits).getD J.fallbackRequest)).map fun response =>
      (response.1, J.responseEncoding.encode response.2)

def encodeOutcome {RuntimeState : Type u} (J : WholeInterface P)
    (outcome : Outcome Request Response Bool RuntimeState) : Interactive.Observation RuntimeState :=
  ⟨some outcome.result, outcome.state,
    outcome.trace.map (fun (request, response) =>
      (J.requestEncoding.encode request, J.responseEncoding.encode response))⟩

/-- World selection determines the opaque state type. The two states are
never boxed into an artificial common representation. -/
abbrev WorldState (_P : Protocol Request Response State RightState) : Bool → Type u
  | false => State
  | true => RightState

def world (P : Protocol Request Response State RightState) (n : Nat) (I : P.Instance n) :
    (right : Bool) → Oracle Request Response (WorldState P right)
  | false => (P.games n I).left
  | true => (P.games n I).right

def initialState (P : Protocol Request Response State RightState) (n : Nat) (I : P.Instance n) :
    (right : Bool) → WorldState P right
  | false => (P.games n I).leftInitial
  | true => (P.games n I).rightInitial

noncomputable def execution (J : WholeInterface P) (code : Interactive.Code)
    (n : Nat) (I : P.Instance n) (right : Bool) (fuel : Nat) :
    ProbComp (Interactive.Configuration (WorldState P right)) :=
  Interactive.eval code (J.bitOracle (world P n I right))
    (Interactive.Configuration.initial (initialState P n I right) (J.input n I)) fuel

/-- For each world every supported final configuration has completed and
respects the query limit. Realization matches the entire observable law,
including the typed world's final state and full transcript. -/
noncomputable def runtime (J : WholeInterface P) (time queries : Nat → Nat) :
    WholeRuntime (goal P) where
  ExecutesWithin F code := ∀ n right finish,
    finish ∈ (J.execution code n (F n) right (time n)).support →
      finish.complete ∧ finish.reverseTrace.length ≤ queries n
  Realizes F A code := ∀ n right,
    (J.execution code n (F n) right (time n)).map Interactive.observe =
      ((A n).run (world P n (F n) right) (initialState P n (F n) right)).map J.encodeOutcome

end WholeInterface

variable {P : Protocol Request Response State RightState} {J : WholeInterface P}
  {time queries : Nat → Nat}

namespace WholeRuntime.Witness

variable {F : InstanceFamily (goal P)} {A : AdversaryFamily (goal P) F}

theorem halts (W : (J.runtime time queries).Witness F A) (n : Nat) (right : Bool) :
    Interactive.HaltsWithin W.code (J.bitOracle (WholeInterface.world P n (F n) right))
      (Interactive.Configuration.initial (WholeInterface.initialState P n (F n) right)
        (J.input n (F n))) (time n) :=
  fun finish h => (W.executes n right finish h).1

/-- The query bound applies to the original typed experiment as well as to
the native implementation: realization preserves the entire transcript. -/
theorem trace_length_le (W : (J.runtime time queries).Witness F A) (n : Nat) (right : Bool)
    (outcome : Outcome Request Response Bool (WholeInterface.WorldState P right))
    (hSupport : outcome ∈ ((A n).run (WholeInterface.world P n (F n) right)
      (WholeInterface.initialState P n (F n) right)).support) :
    outcome.trace.length ≤ queries n := by
  have hEncoded : J.encodeOutcome outcome ∈
      (((A n).run (WholeInterface.world P n (F n) right)
        (WholeInterface.initialState P n (F n) right)).map J.encodeOutcome).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨outcome, hSupport, rfl⟩
  rw [← W.realizes n right, PMF.mem_support_map_iff] at hEncoded
  obtain ⟨finish, hFinish, hEq⟩ := hEncoded
  have hLength := congrArg (fun o : Interactive.Observation (WholeInterface.WorldState P right) =>
    o.trace.length) hEq
  have hLength' : finish.reverseTrace.length = outcome.trace.length := by
    simpa [Interactive.observe, WholeInterface.encodeOutcome] using hLength
  rw [← hLength']
  exact (W.executes n right finish hFinish).2

/-- Extra fuel preserves the whole final configuration distribution,
including the machine state that observation discards. -/
theorem execution_stable (W : (J.runtime time queries).Witness F A) (n : Nat) (right : Bool)
    {fuel : Nat} (ht : time n ≤ fuel) :
    J.execution W.code n (F n) right fuel = J.execution W.code n (F n) right (time n) :=
  Interactive.eval_eq_of_halts _ _ _ _ _ ((W.halts n right).mono ht) (W.halts n right)

def mono (W : (J.runtime time queries).Witness F A)
    {time' queries' : Nat → Nat} (ht : ∀ n, time n ≤ time' n) (hq : ∀ n, queries n ≤ queries' n) :
    (J.runtime time' queries').Witness F A where
  code := W.code
  executes := by
    intro n right finish h
    rw [W.execution_stable n right (ht n)] at h
    obtain ⟨done, calls⟩ := W.executes n right finish h
    exact ⟨done, calls.trans (hq n)⟩
  realizes := by
    intro n right
    rw [W.execution_stable n right (ht n)]
    exact W.realizes n right

end WholeRuntime.Witness

/-- Budget weakening is a composable reduction that emits the unchanged
finite program and runs it against the same stateful oracles. -/
def WholeInterface.relax (J : WholeInterface P) {time queries time' queries' : Nat → Nat}
    (ht : ∀ n, time n ≤ time' n) (hq : ∀ n, queries n ≤ queries' n) :
    WholeRuntime.WholeReduction (Reduction.id (goal P)) (J.runtime time queries)
      (J.runtime time' queries') where
  compiler := .identity
  mapWitness _ _ W := W.mono ht hq
  code_eq _ _ _ := rfl

theorem WholeInterface.bounded_mono {time' queries' : Nat → Nat}
    {F : InstanceFamily (goal P)} {ε δ : Nat → ℝ≥0∞}
    (h : BoundedByOnWithin (goal P) (J.runtime time' queries').adversaries F ε)
    (ht : ∀ n, time n ≤ time' n) (hq : ∀ n, queries n ≤ queries' n) (hεδ : ∀ n, ε n ≤ δ n) :
    BoundedByOnWithin (goal P) (J.runtime time queries).adversaries F δ :=
  (J.relax ht hq).bounded F (h.mono hεδ)

namespace WholeRuntime.WholeReduction

variable {G : CryptoGoal.{v}} {X : WholeRuntime G} {r : Reduction G (goal P)}
  (T : WholeReduction r X (J.runtime time queries))

/-- Any source runtime may compile to this interface. In each target world
the emitted code halts under its advertised time budget. -/
theorem compiler_halts (F A) (W : X.Witness F A) (n : Nat) (right : Bool) :
    Interactive.HaltsWithin (T.compiler.run W.code)
      (J.bitOracle (WholeInterface.world P n (r.mapFamily F n) right))
      (Interactive.Configuration.initial
        (WholeInterface.initialState P n (r.mapFamily F n) right)
        (J.input n (r.mapFamily F n))) (time n) :=
  fun finish h => (T.compiler_executes F A W n right finish h).1

/-- The query limit counts the actual transcript of each emitted run. -/
theorem compiler_queries (F A) (W : X.Witness F A) (n : Nat) (right : Bool)
    (finish : Interactive.Configuration (WholeInterface.WorldState P right))
    (h : finish ∈ (J.execution (T.compiler.run W.code) n (r.mapFamily F n) right
        (time n)).support) :
    finish.reverseTrace.length ≤ queries n :=
  (T.compiler_executes F A W n right finish h).2

/-- Even when a caller supplies extra fuel the emitted code implements the
same typed outcome, including the state and the full transcript. -/
theorem emitted_observation (F A) (W : X.Witness F A) (n : Nat) (right : Bool)
    {fuel : Nat} (ht : time n ≤ fuel) :
    (J.execution (T.compiler.run W.code) n (r.mapFamily F n) right fuel).map
      Interactive.observe =
      ((r.mapAdversaryFamily F A n).run
        (WholeInterface.world P n (r.mapFamily F n) right)
        (WholeInterface.initialState P n (r.mapFamily F n) right)).map J.encodeOutcome := by
  rw [← T.code_eq F A W, (T.mapWitness F A W).execution_stable n right ht]
  exact (T.mapWitness F A W).realizes n right

end WholeRuntime.WholeReduction
end CryptoOracle
