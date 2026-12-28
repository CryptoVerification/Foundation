module

public import Foundation.Symmetric.SecretPrefixMAC.Link
public import Foundation.Symmetric.SecretPrefixMAC.MergeJointTrace

/-!
# Final verification in the secret-prefix MAC game

Final verification on the state of the very same execution. The raw
answer crosses the submission port once. Key generation, private signing,
and the final tag computation are challenger operations. The checked
observation still contains the caller's and lower port's complete histories.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
open MergeJoint (Joint)
set_option maxHeartbeats 800000

variable {κ n : Nat} {State : Type}
  {hash : Oracle (Message κ) (Tag n) State} {initial : Bits n} {terminal : Bits κ}
  {engine : Engine κ n State} {p : PublicAttack κ n}
  {code : Code} {input : Buffer} {space fuel : Nat}

abbrev Verified (κ n : Nat) (State : Type) := MergeJoint.Checked κ n State (Report κ n State)

def pack (j : Joint κ n State) : Verified κ n State :=
  ⟨j.key, encodeHistory j.prior, j.final, j.reply⟩

def unpack (x : Verified κ n State) : Option (Joint κ n State) :=
  (readHistory x.prior).map fun h => ⟨x.key, h, x.final, x.reply⟩

@[simp] theorem unpack_pack (j : Joint κ n State) : unpack (pack j) = some j := by
  simp [pack, unpack]

theorem pack_injective : Function.Injective (pack (κ := κ) (n := n) (State := State)) := by
  intro a b e
  simpa using congrArg unpack e

noncomputable def check (hash : Oracle (Message κ) (Tag n) State) (key : Key κ) :
    Option (Report κ n State) → PMF (Option (Verified κ n State))
  | none => PMF.pure none
  | some out => match (answerWire κ n).decode out.answer with
    | none => PMF.pure none
    | some answer =>
      (tag hash key out.state.2.1 answer.1).map fun r => some ⟨key, out, r.1, r.2⟩

noncomputable def verified (engine : Engine κ n State)
    (hash : Oracle (Message κ) (Tag n) State) (image : Code) (input : Buffer)
    (fuel : Nat) (state : State) : PMF (Option (Verified κ n State)) :=
  (keygen κ).bind fun key =>
    ((execution engine hash key image input fuel state).map read).bind (check hash key)

def wins (messageLimit : Nat) : Option (Verified κ n State) → Bool
  | none => false
  | some v => match (answerWire κ n).decode v.prior.answer with
    | none => false
    | some a => decide (v.reply = a.2) && decide (a.1 ∉ v.prior.state.2.2) &&
        decide (a.1.length ≤ messageLimit)

theorem wins_pack (messageLimit : Nat) (j : Joint κ n State) :
    wins messageLimit (some (pack j)) =
      MergeJoint.Shared.accept messageLimit (MergeJoint.fromCompiled
        (MergeJoint.compiledCheck j)) := by
  simp only [wins, pack, encodeHistory, Machine.FiniteBitEncoding.decode_encode]
  rfl

theorem Correct.checked_law (C : Correct engine hash initial terminal)
    (W : Implements (wire κ n) code space fuel (.initial () input) p) (state : State) :
    verified engine hash (link .simulate code) input fuel state =
      (MergeJoint.jointGame hash initial terminal state [] p).map (some ∘ pack) := by
  rw [verified, MergeJoint.jointGame, PMF.map_bind]
  congr 1
  funext key
  rw [C.trace W, PMF.bind_map, PMF.map_bind]
  congr 1
  funext out
  simp only [Function.comp_def, check, encodeHistory, Machine.FiniteBitEncoding.decode_encode,
    PMF.map_comp]
  rfl

theorem Correct.game (C : Correct engine hash initial terminal)
    (W : Implements (wire κ n) code space fuel (.initial () input) p)
    (state : State) (messageLimit : Nat) :
    (verified engine hash (link .simulate code) input fuel state).map (wins messageLimit) =
      SecretPrefixMAC.game hash state messageLimit (mergeAttack initial terminal [] p) := by
  rw [C.checked_law W, ← MergeJoint.compiled_success, ← MergeJoint.joint_compiled]
  simp only [PMF.map_comp, Function.comp_def, wins_pack]

/-- Recover a completed run and its exact lower query counts. The final
verification adds one call, even when the submitted message is oversized. -/
theorem Correct.queries (C : Correct engine hash initial terminal)
    (W : Implements (wire κ n) code space fuel (.initial () input) p)
    {lh lm qH qT qC : Nat} (b : PublicBudget lh lm p qH qT qC) (state : State)
    (out : Option (Verified κ n State))
    (h : out ∈ (verified engine hash (link .simulate code) input fuel state).support) :
    ∃ v, out = some v ∧ v.prior.rounds.length ≤ qH + qT + qC ∧
      v.prior.calls.countP (fun e => e.1.isLeft) ≤ qH + qC ∧
      v.prior.calls.countP (fun e => e.1.isRight) ≤ qT ∧
      v.prior.calls.length + 1 ≤ qH + qT + qC + 1 := by
  rw [C.checked_law W, PMF.mem_support_map_iff] at h
  obtain ⟨j, hj, rfl⟩ := h
  have counts := MergeJoint.joint_queries hash initial terminal state [] p b j hj
  refine ⟨pack j, rfl, ?_⟩
  simpa only [Function.comp_apply, pack, encodeHistory, ServiceCompiler.Observation.calls,
    List.length_map, List.flatMap_map, MergeJoint.publicCheck, MergeJoint.compiledCheck,
    MergeJoint.publicView, MergeJoint.compiledView, MergeJoint.Record.publicRun, Program.mapState]
    using counts

theorem answer_length (a : MergeJoint.Answer κ n) :
    a.1.length ≤ ((answerWire κ n).encode a).length := by
  rw [answerWire, Machine.FiniteBitEncoding.prod_encode_length]
  have hm : ((fixedBits κ).list.encode a.1).length = a.1.length * (2 * κ + 2) + 1 :=
    SimulatorIdealService.hashRequest_length _
  have h := Nat.mul_le_mul_left a.1.length (show 1 ≤ 2 * κ + 2 by omega)
  rw [hm]
  omega

/-- The domain test in the game does not restrict source programs.
The physical output port, including on rejected answers, bounds the length. -/
theorem joint_answer_length
    (W : Implements (wire κ n) code space fuel (.initial () input) p)
    (j : Joint κ n State) (state : State)
    (hj : j ∈ (MergeJoint.jointGame hash initial terminal state [] p).support) :
    j.prior.result.1.length ≤ space := by
  have hs : MergeJoint.publicView j.prior ∈ (p.run
      (publicOracle ((Foundation.Hash.candidate initial terminal).world hash) j.key)
      (([], state), [])).support := by
    erw [← MergeJoint.history_public, PMF.mem_support_map_iff]
    exact ⟨j.prior, (MergeJoint.joint_history hash initial terminal state [] p j hj).1, rfl⟩
  exact (answer_length j.prior.result).trans (W.answer_length _ _ _ hs)

end Foundation.Symmetric.SecretPrefixMAC.Whole
