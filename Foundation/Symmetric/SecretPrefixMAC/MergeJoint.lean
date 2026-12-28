module

public import Foundation.Probability.Relation
public import Foundation.Symmetric.SecretPrefixMAC.SimulatorMerge

/-!
# A common law for public and inlined executions

A common law of the public and inlined runs. Every public request and
response is paired with the backend transcript used to implement that call.
The records are mathematical observations of the interpreter. The caller
does not have access to this bookkeeping or to the hidden state.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.MergeJoint

open CryptoOracle Foundation.Probability

section Inlining

/-- The two transcripts use different units. A public call can correspond
to zero, one or many backend requests. -/
structure Record (Q R A U V P S : Type) where
  result : A
  saved : P
  state : S
  rounds : List ((Q × R) × List (U × V))

variable {Q R A U V P S : Type}

def Record.publicRun (out : Record Q R A U V P S) : Outcome Q R A (P × S) :=
  ⟨out.result, (out.saved, out.state), out.rounds.map Prod.fst⟩

def Record.backendRun (out : Record Q R A U V P S) : Outcome U V (P × A) S :=
  ⟨(out.saved, out.result), out.state, out.rounds.flatMap Prod.snd⟩

variable (step : P → Q → Program U V (P × R)) (backend : Oracle U V S)

/-- Run each inlined procedure exactly once and keep its whole outcome,
then continue with its returned response, private state and oracle state. -/
noncomputable def run :
    Program Q R A → P → S → PMF (Record Q R A U V P S)
  | .done x, saved, state => PMF.pure ⟨x, saved, state, []⟩
  | .coin next, saved, state => sampleBit.bind fun b => run (next b) saved state
  | .query q next, saved, state =>
    ((step saved q).run backend state).bind fun first =>
      (run (next first.result.2) first.result.1 first.state).map fun out =>
        { out with rounds := ((q, first.result.2), first.trace) :: out.rounds }

theorem run_public (p : Program Q R A) (saved : P) (state : S) :
    (run step backend p saved state).map Record.publicRun =
      p.run (Program.statefulOracle step backend) (saved, state) := by
  induction p generalizing saved state with
  | done x => simp only [run, Program.run, PMF.pure_map, Record.publicRun, List.map_nil]
  | coin next ih =>
    simp only [run, Program.run, PMF.map_bind]
    exact congrArg (PMF.bind sampleBit) (funext fun b => ih b saved state)
  | query q next ih =>
    simp only [run, Program.run, Program.statefulOracle, PMF.map_bind, PMF.bind_map,
      Function.comp_def]
    congr 1
    funext first
    rw [← ih first.result.2 first.result.1 first.state, PMF.map_comp, PMF.map_comp]
    rfl

theorem run_backend (p : Program Q R A) (saved : P) (state : S) :
    (run step backend p saved state).map Record.backendRun =
      (Program.inlineState step saved p).run backend state := by
  induction p generalizing saved state with
  | done x =>
    simp only [run, Program.inlineState, Program.run, PMF.pure_map, Record.backendRun,
      List.flatMap_nil]
  | coin next ih =>
    simp only [run, Program.inlineState, Program.run, PMF.map_bind]
    exact congrArg (PMF.bind sampleBit) (funext fun b => ih b saved state)
  | query q next ih =>
    rw [run, PMF.map_bind, Program.inlineState, Program.run_bind]
    congr 1
    funext first
    rw [← ih first.result.2 first.result.1 first.state, PMF.map_comp, PMF.map_comp]
    rfl

/-- Each recorded block comes from a single execution of its defining
procedure, with that exact request, reply and backend trace. -/
theorem run_round (p : Program Q R A) (saved : P) (state : S)
    (out : Record Q R A U V P S) (ho : out ∈ (run step backend p saved state).support)
    (round) (hr : round ∈ out.rounds) :
    ∃ saved' state' first, first ∈ ((step saved' round.1.1).run backend state').support ∧
      first.result.2 = round.1.2 ∧ first.trace = round.2 := by
  induction p generalizing saved state out with
  | done x =>
    rw [run, PMF.mem_support_pure_iff] at ho
    subst out
    contradiction
  | coin next ih =>
    rw [run, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, _, h⟩ := ho
    exact ih b saved state out h hr
  | query q next ih =>
    rw [run, PMF.mem_support_bind_iff] at ho
    obtain ⟨first, hf, h⟩ := ho
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨tail, ht, rfl⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨saved, state, first, hf, rfl, rfl⟩
    · exact ih first.result.2 first.result.1 first.state tail ht hr

end Inlining

variable {κ n : Nat} {State : Type}

abbrev Table (κ n : Nat) := Foundation.Hash.CompressionTable (Bits κ) (Bits n)
abbrev Answer (κ n : Nat) := Message κ × Tag n
abbrev History (κ n : Nat) (State : Type) :=
  Record (PublicRequest κ n) (Tag n) (Answer κ n) (Request κ) (Tag n)
    (Table κ n) (State × List (Message κ))

def publicView (h : History κ n State) :
    Outcome (PublicRequest κ n) (Tag n) (Answer κ n)
      ((Table κ n × State) × List (Message κ)) :=
  Program.mapState mergeState h.publicRun

def compiledView (h : History κ n State) :
    Outcome (Request κ) (Tag n) (Answer κ n) (State × List (Message κ)) :=
  ⟨h.result, h.state, h.rounds.flatMap Prod.snd⟩

variable (hash : Oracle (Message κ) (Tag n) State) (key : Key κ)
  (initial : Bits n) (terminal : Bits κ) (state : State) (signed : List (Message κ))
  (table : Table κ n) (attack : PublicAttack κ n)

noncomputable def history : PMF (History κ n State) :=
  run (mergeProcedure initial terminal) (oracle hash key) attack table (state, signed)

/-- Public projection retains the compression table and the entire
three-window transcript. -/
theorem history_public :
    (history hash key initial terminal state signed table attack).map publicView =
      attack.run (publicOracle ((Foundation.Hash.candidate initial terminal).world hash) key)
        ((table, state), signed) := by
  change (history hash key initial terminal state signed table attack).map
    (Program.mapState mergeState ∘ Record.publicRun) = _
  rw [← PMF.map_comp, history, run_public]
  exact Program.run_state_map mergeState _ _ (mergeProcedure_step hash key initial terminal)
    attack (table, (state, signed))

/-- The other projection agrees with the uninstrumented merged program,
including every actual backend request and response. -/
theorem history_compiled :
    (history hash key initial terminal state signed table attack).map compiledView =
      (mergeAttack initial terminal table attack).run (oracle hash key) (state, signed) := by
  rw [mergeAttack, Program.run_bind, ← run_backend]
  simp only [history, PMF.bind_map, Program.run, PMF.pure_map, List.append_nil]
  rfl

noncomputable def coupling :
    Coupling
      (attack.run (publicOracle ((Foundation.Hash.candidate initial terminal).world hash) key)
        ((table, state), signed))
      ((mergeAttack initial terminal table attack).run (oracle hash key) (state, signed)) :=
  Coupling.ofProjections _ publicView compiledView
    (history_public hash key initial terminal state signed table attack)
    (history_compiled hash key initial terminal state signed table attack)

/-- The common history also witnesses pointwise agreement on the returned
answer, the final hash state and all signed messages. -/
theorem coupling_agrees (out)
    (h : out ∈ (coupling hash key initial terminal state signed table attack).joint.support) :
    out.1.result = out.2.result ∧ out.1.state.1.2 = out.2.state.1 ∧
      out.1.state.2 = out.2.state.2 ∧
      ∃ rounds : List ((PublicRequest κ n × Tag n) × List (Request κ × Tag n)),
        out.1.trace = rounds.map Prod.fst ∧ out.2.trace = rounds.flatMap Prod.snd := by
  simp only [coupling, Coupling.ofProjections, PMF.mem_support_map_iff] at h
  obtain ⟨record, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, record.rounds, rfl, rfl⟩

end Foundation.Symmetric.SecretPrefixMAC.MergeJoint
