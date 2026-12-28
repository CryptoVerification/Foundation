module

public import Foundation.Symmetric.SecretPrefixMAC.MergeBudget
public import Foundation.Symmetric.SecretPrefixMAC.MergeJointGame

/-!
# Aligning transcripts after simulator inlining

Transcript alignment for the abstract merge. Public hash and signing
calls are forwarded with their original response. Compression can add one
hash call and cannot add a signing call. The final verification has its own
reply, outside the caller's trace.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.MergeJoint

open CryptoOracle Foundation.Probability

variable {κ n : Nat} {State : Type}

abbrev Round (κ n : Nat) := (PublicRequest κ n × Tag n) × List (Request κ × Tag n)

def Faithful : Round κ n → Prop
  | ((.inl req, reply), block) => block = [(req, reply)]
  | ((.inr _, reply), block) => block = [] ∨ ∃ m, block = [(.inl m, reply)]

def publicSignatures (trace : List (PublicRequest κ n × Tag n)) : List (Message κ × Tag n) :=
  trace.filterMap fun
    | (.inl (.inr m), t) => some (m, t)
    | _ => none

def signatures (trace : List (Request κ × Tag n)) : List (Message κ × Tag n) :=
  trace.filterMap fun
    | (.inr m, t) => some (m, t)
    | _ => none

theorem signatures_eq (rounds : List (Round κ n)) (ok : ∀ r ∈ rounds, Faithful r) :
    publicSignatures (rounds.map Prod.fst) = signatures (rounds.flatMap Prod.snd) := by
  induction rounds with
  | nil => rfl
  | cons r rs ih =>
    have hr := ok r List.mem_cons_self
    have ht := ih fun a ha => ok a (List.mem_cons_of_mem _ ha)
    unfold publicSignatures signatures at ht ⊢
    obtain ⟨⟨req, t⟩, block⟩ := r
    cases req with
    | inl req =>
      change block = [(req, t)] at hr
      subst block
      cases req <;> simp [ht]
    | inr req =>
      change block = [] ∨ ∃ m, block = [(.inl m, t)] at hr
      rcases hr with rfl | ⟨m, rfl⟩ <;> simp [ht]

variable (hash : Oracle (Message κ) (Tag n) State) (key : Key κ)

theorem signed_state (p : Attack κ n) (st : State × List (Message κ)) (out)
    (ho : out ∈ (p.run (oracle hash key) st).support) :
    out.state.2 = ((signatures out.trace).map Prod.fst).reverse ++ st.2 := by
  induction p generalizing st out with
  | done result =>
    rw [Program.run, PMF.mem_support_pure_iff] at ho
    subst out
    rfl
  | coin next ih =>
    rw [Program.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, _, ho⟩ := ho
    exact ih b st out ho
  | query req next ih =>
    rw [Program.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨first, hf, ho⟩ := ho
    rw [PMF.mem_support_map_iff] at ho
    obtain ⟨tail, ht, rfl⟩ := ho
    have h := ih first.2 first.1 tail ht
    cases req <;> rw [oracle, PMF.mem_support_map_iff] at hf <;>
      obtain ⟨answer, _, rfl⟩ := hf <;>
      simp [signatures, List.reverse_cons, List.append_assoc] at h ⊢ <;> exact h

variable (initial : Bits n) (terminal : Bits κ)

theorem procedure_faithful (table : Table κ n) (st : State × List (Message κ))
    (req : PublicRequest κ n) (out)
    (ho : out ∈ ((mergeProcedure initial terminal table req).run (oracle hash key) st).support) :
    Faithful ((req, out.result.2), out.trace) := by
  cases req with
  | inl req =>
    rw [mergeProcedure, Program.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨answer, _, ho⟩ := ho
    rw [Program.run, PMF.pure_map, PMF.mem_support_pure_iff] at ho
    subst out
    rfl
  | inr input =>
    cases cached : table.lookup input with
    | some reply =>
      simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached, Program.inline,
        Program.run, PMF.mem_support_pure_iff] at ho
      subst out
      exact Or.inl rfl
    | none =>
      cases found : Foundation.Hash.terminalMessage initial terminal table input with
      | some m =>
        simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached, found, Program.inline,
          simulatorROMHandler, Program.bind, Program.run, PMF.mem_support_bind_iff,
          PMF.pure_map, PMF.mem_support_pure_iff] at ho
        obtain ⟨answer, _, rfl⟩ := ho
        exact Or.inr ⟨m, rfl⟩
      | none =>
        simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached, found, Program.inline,
          simulatorROMHandler, Program.sampleBitsWith_bind, Program.bind,
            Program.sampleBitsWith_run,
          Program.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
        obtain ⟨answer, _, rfl⟩ := ho
        exact Or.inl rfl

variable (state : State) (table : Table κ n) (attack : PublicAttack κ n)

theorem history_faithful (signed : List (Message κ)) (out)
    (ho : out ∈ (history hash key initial terminal state signed table attack).support) :
    ∀ r ∈ out.rounds, Faithful r := by
  intro r hr
  obtain ⟨saved, st, first, hf, hreply, htrace⟩ :=
    run_round (mergeProcedure initial terminal) (oracle hash key) attack table
      (state, signed) out ho r hr
  have h := procedure_faithful hash key initial terminal saved st r.1.1 first hf
  rw [hreply, htrace] at h
  exact h

theorem joint_history (j : Joint κ n State)
    (hj : j ∈ (jointGame hash initial terminal state table attack).support) :
    j.prior ∈ (history hash j.key initial terminal state [] table attack).support ∧
    (j.final, j.reply) ∈ (tag hash j.key j.prior.state.1 j.prior.result.1).support := by
  rw [jointGame, PMF.mem_support_bind_iff] at hj
  obtain ⟨key, _, hj⟩ := hj
  rw [PMF.mem_support_bind_iff] at hj
  obtain ⟨out, ho, hj⟩ := hj
  rw [PMF.mem_support_map_iff] at hj
  obtain ⟨answer, ha, rfl⟩ := hj
  exact ⟨ho, ha⟩

theorem joint_compiled_support (j : Joint κ n State)
    (hj : j ∈ (jointGame hash initial terminal state table attack).support) :
    (compiledCheck j).prior ∈ ((mergeAttack initial terminal table attack).run
      (oracle hash j.key) (state, [])).support := by
  rw [← history_compiled, PMF.mem_support_map_iff]
  exact ⟨j.prior, (joint_history hash initial terminal state table attack j hj).1, rfl⟩

/-- The signing transcript includes the response to every signing request,
in order. The oracle stores the corresponding messages in reverse order. -/
theorem joint_signatures (j : Joint κ n State)
    (hj : j ∈ (jointGame hash initial terminal state table attack).support) :
    (∀ r ∈ j.prior.rounds, Faithful r) ∧
    publicSignatures (publicCheck j).prior.trace = signatures (compiledCheck j).prior.trace ∧
    j.prior.state.2 = ((publicSignatures (publicCheck j).prior.trace).map Prod.fst).reverse := by
  have h := history_faithful hash j.key initial terminal state table attack [] j.prior
    (joint_history hash initial terminal state table attack j hj).1
  refine ⟨h, signatures_eq j.prior.rounds h, ?_⟩
  have hsig := signed_state hash j.key (mergeAttack initial terminal table attack) (state, [])
    (compiledCheck j).prior (joint_compiled_support hash initial terminal state table attack j hj)
  rw [List.append_nil] at hsig
  exact hsig.trans (congrArg (fun xs => (xs.map Prod.fst).reverse)
    (signatures_eq j.prior.rounds h).symm)

theorem public_queries {lh lm qH qT qC : Nat}
    (b : PublicBudget lh lm attack qH qT qC) : attack.BoundedQueries (qH + qT + qC) := by
  induction b with
  | done result qH qT qC => exact .done _ _
  | hash m next qH qT qC _ _ ih =>
    simpa only [Nat.add_right_comm] using
      Program.BoundedQueries.query (.inl (.inl m)) next (qH + qT + qC) ih
  | sign m next qH qT qC _ _ ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Program.BoundedQueries.query (.inl (.inr m)) next (qH + qT + qC) ih
  | compression input next qH qT qC _ ih =>
    exact .query (.inr input) next (qH + qT + qC) ih
  | coin next qH qT qC _ ih => exact .coin next _ ih

/-- Query bounds apply on the same sample that supplies the verification
reply. The last summand counts the separate final hash call. -/
theorem joint_queries {lh lm qH qT qC : Nat} (b : PublicBudget lh lm attack qH qT qC)
    (j : Joint κ n State) (hj : j ∈ (jointGame hash initial terminal state table attack).support) :
    (publicCheck j).prior.trace.length ≤ qH + qT + qC ∧
    (compiledCheck j).prior.trace.countP (fun e => e.1.isLeft) ≤ qH + qC ∧
    (compiledCheck j).prior.trace.countP (fun e => e.1.isRight) ≤ qT ∧
    (compiledCheck j).prior.trace.length + 1 ≤ qH + qT + qC + 1 := by
  have hp : (publicCheck j).prior ∈ (attack.run
      (publicOracle ((Foundation.Hash.candidate initial terminal).world hash) j.key)
      ((table, state), [])).support := by
    erw [← history_public, PMF.mem_support_map_iff]
    exact ⟨j.prior, (joint_history hash initial terminal state table attack j hj).1, rfl⟩
  have hc := joint_compiled_support hash initial terminal state table attack j hj
  have budget := b.merged_budget initial terminal table (table.length + qC) le_rfl
  obtain ⟨hh, ht⟩ := budget.trace_counts _ _ _ hc
  refine ⟨(public_queries attack b).trace_length_le _ _ _ hp, hh, ht, ?_⟩
  have hl := budget.queries.trace_length_le _ _ _ hc
  omega

end Foundation.Symmetric.SecretPrefixMAC.MergeJoint
