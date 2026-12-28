module

public import Foundation.Symmetric.SecretPrefixMAC.MergeJoint

/-!
# Extending the common history through the MAC game

Extend the common history through the original final verification step.
Both projections retain the actual verification reply, the state before and
after verification, the result of the caller and the sampled key. Records
are used only by the semantics. Neither interface exposes the private fields.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.MergeJoint

open CryptoOracle Foundation.Probability

variable {κ n : Nat} {State : Type}

structure Checked (κ n : Nat) (S X : Type) where
  key : Key κ
  prior : X
  final : S
  reply : Tag n

abbrev Public (κ n : Nat) (State : Type) :=
  Checked κ n (Table κ n × State)
    (Outcome (PublicRequest κ n) (Tag n) (Answer κ n) ((Table κ n × State) × List (Message κ)))

abbrev Compiled (κ n : Nat) (State : Type) :=
  Checked κ n State (Outcome (Request κ) (Tag n) (Answer κ n) (State × List (Message κ)))

abbrev Joint (κ n : Nat) (State : Type) := Checked κ n State (History κ n State)

def publicCheck (j : Joint κ n State) : Public κ n State :=
  ⟨j.key, publicView j.prior, (j.prior.saved, j.final), j.reply⟩

def compiledCheck (j : Joint κ n State) : Compiled κ n State :=
  ⟨j.key, compiledView j.prior, j.final, j.reply⟩

/-- The information retained in the same units on both sides. -/
structure Shared (κ n : Nat) (State : Type) where
  key : Key κ
  result : Answer κ n
  state : State
  signed : List (Message κ)
  final : State
  reply : Tag n

def fromPublic (p : Public κ n State) : Shared κ n State :=
  ⟨p.key, p.prior.result, p.prior.state.1.2, p.prior.state.2, p.final.2, p.reply⟩

def fromCompiled (p : Compiled κ n State) : Shared κ n State :=
  ⟨p.key, p.prior.result, p.prior.state.1, p.prior.state.2, p.final, p.reply⟩

def Shared.accept (messageLimit : Nat) (x : Shared κ n State) : Bool :=
  decide (x.reply = x.result.2) && decide (x.result.1 ∉ x.signed) &&
    decide (x.result.1.length ≤ messageLimit)

variable (hash : Oracle (Message κ) (Tag n) State) (initial : Bits n) (terminal : Bits κ)
  (state : State) (table : Table κ n) (attack : PublicAttack κ n)

/-- The final hash call continues from the state of the same run. -/
noncomputable def jointGame : PMF (Joint κ n State) :=
  (keygen κ).bind fun key =>
    (history hash key initial terminal state [] table attack).bind fun out =>
      (tag hash key out.state.1 out.result.1).map fun answer =>
        ⟨key, out, answer.1, answer.2⟩

noncomputable def publicGameFull : PMF (Public κ n State) :=
  let world := (Foundation.Hash.candidate initial terminal).world hash
  (keygen κ).bind fun key =>
    (attack.run (publicOracle world key) ((table, state), [])).bind fun out =>
      (tag (Program.adaptOracle Sum.inl id world) key out.state.1 out.result.1).map
        fun answer => ⟨key, out, answer.1, answer.2⟩

noncomputable def compiledGameFull : PMF (Compiled κ n State) :=
  (keygen κ).bind fun key =>
    ((mergeAttack initial terminal table attack).run (oracle hash key) (state, [])).bind fun out =>
      (tag hash key out.state.1 out.result.1).map fun answer =>
        ⟨key, out, answer.1, answer.2⟩

theorem joint_public :
    (jointGame hash initial terminal state table attack).map publicCheck =
      publicGameFull hash initial terminal state table attack := by
  rw [jointGame, publicGameFull, PMF.map_bind]
  congr 1
  funext key
  erw [← history_public hash key initial terminal state [] table attack, PMF.bind_map, PMF.map_bind]
  congr 1
  funext out
  simp only [Function.comp_def, tag, Program.adaptOracle, Foundation.Hash.Simulator.world,
    PMF.map_comp, id_eq]
  rfl

theorem joint_compiled :
    (jointGame hash initial terminal state table attack).map compiledCheck =
      compiledGameFull hash initial terminal state table attack := by
  rw [jointGame, compiledGameFull, PMF.map_bind]
  congr 1
  funext key
  rw [← history_compiled hash key initial terminal state [] table attack,
    PMF.bind_map, PMF.map_bind]
  congr 1
  funext out
  rw [PMF.map_comp]
  rfl

noncomputable def gameCoupling :
    Coupling (publicGameFull hash initial terminal state table attack)
      (compiledGameFull hash initial terminal state table attack) :=
  Coupling.ofProjections _ publicCheck compiledCheck
    (joint_public hash initial terminal state table attack)
    (joint_compiled hash initial terminal state table attack)

theorem gameCoupling_agrees (out)
    (h : out ∈ (gameCoupling hash initial terminal state table attack).joint.support) :
    fromPublic out.1 = fromCompiled out.2 ∧ out.1.prior.state.1.1 = out.1.final.1 ∧
      ∃ rounds : List ((PublicRequest κ n × Tag n) × List (Request κ × Tag n)),
        out.1.prior.trace = rounds.map Prod.fst ∧ out.2.prior.trace = rounds.flatMap Prod.snd := by
  simp only [gameCoupling, Coupling.ofProjections, PMF.mem_support_map_iff] at h
  obtain ⟨j, _, rfl⟩ := h
  exact ⟨rfl, rfl, j.prior.rounds, rfl, rfl⟩

/-- An equality of joint distributions, after forgetting only the private
simulator table and the two differently typed transcripts. -/
theorem shared_law :
    (compiledGameFull hash initial terminal state table attack).map fromCompiled =
      (publicGameFull hash initial terminal state table attack).map fromPublic := by
  rw [← joint_compiled, ← joint_public, PMF.map_comp, PMF.map_comp]
  rfl

theorem public_success (messageLimit : Nat) :
    ((publicGameFull hash initial terminal state table attack).map fromPublic).map
        (Shared.accept messageLimit) =
      publicGame ((Foundation.Hash.candidate initial terminal).world hash)
        (table, state) messageLimit attack := by
  simp only [publicGameFull, publicGame, PMF.map_bind, PMF.map_comp, Function.comp_def,
    verify, fromPublic, Shared.accept]

theorem compiled_success (messageLimit : Nat) :
    ((compiledGameFull hash initial terminal state table attack).map fromCompiled).map
        (Shared.accept messageLimit) =
      game hash state messageLimit (mergeAttack initial terminal table attack) := by
  simp only [compiledGameFull, game, PMF.map_bind, PMF.map_comp, Function.comp_def,
    verify, fromCompiled, Shared.accept]

/-- Recover the original game theorem by a common observation of the
stronger joint law. -/
theorem success (messageLimit : Nat) :
    game hash state messageLimit (mergeAttack initial terminal table attack) =
      publicGame ((Foundation.Hash.candidate initial terminal).world hash)
        (table, state) messageLimit attack := by
  rw [← compiled_success, shared_law, public_success]

end Foundation.Symmetric.SecretPrefixMAC.MergeJoint
