module

public import Foundation.Hash.Native.Simulator.UniformLimits
public import Foundation.Oracle.ServicePacketBounds
public import Foundation.Symmetric.SecretPrefixMAC.MergeCompression
public import Foundation.Symmetric.SecretPrefixMAC.Service

/-!
# Correctness of the secret-prefix MAC link

Correctness of the MAC service link. The same lower port answers public
and simulated hash queries. The signing list is retained across the entire
interaction, including every compression call.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole
open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
open SimulatorIdealService (hashRequest rawQuery)
open SimulatorUniform (uniformTime uniformSpace compressionLaw)
open MergeJoint (Table Answer History)
set_option maxHeartbeats 800000

variable {κ n : Nat} {State : Type}
  {hash : Oracle (Message κ) (Tag n) State} {key : Key κ}
  {initial : Bits n} {terminal : Bits κ} {engine : Engine κ n State}

structure Correct (engine : Engine κ n State) (hash : Oracle (Message κ) (Tag n) State)
    (initial : Bits n) (terminal : Bits κ) : Prop where
  law : ∀ t s q, (engine.invoke t s (rawQuery q)).map Prod.fst =
    compressionLaw initial terminal hash t s q
  time : ∀ t s (q : SimulatorIdealService.Key n κ) out,
    out ∈ (engine.invoke t s (rawQuery q)).support →
    out.2 ≤ uniformTime n κ t.length
  space : ∀ count, engine.peak count ≤ uniformSpace n κ count

/-- An arbitrary original program sees the same response and the exact
lower call transcript, including the silent branches. -/
theorem Correct.matches_port (C : Correct engine hash initial terminal) (key : Key κ) :
    Matches (wire κ n) (ports engine hash key .simulate)
      (specification hash key initial terminal) := by
  rintro ⟨table, state, signed⟩ q
  cases q with
  | inl req =>
    cases req <;>
      simp only [ports, wire, queryWire, direct, SimulatorUniform.decode_blocks, Option.getD_some,
        Bool.false_eq_true, if_false, if_true, specification, mergeProcedure, Program.run,
        PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.pure_map, Codec.packet, directReply,
        Reply.erase] <;> rfl
  | inr q =>
    simp only [wire, queryWire, ports, specification, merge_compression, PMF.map_comp]
    rw [← C.law, PMF.map_comp]
    rfl

noncomputable def execution (engine : Engine κ n State)
    (hash : Oracle (Message κ) (Tag n) State) (key : Key κ) (image : Code)
    (input : Buffer) (fuel : Nat) (state : State) : PMF (Option (Completed κ n State)) :=
  run image retained (ports engine hash key) fuel input ([], state, [])

variable {p : PublicAttack κ n} {code : Code} {input : Buffer} {space fuel : Nat}

theorem Correct.trace (C : Correct engine hash initial terminal)
    (W : Implements (wire κ n) code space fuel (.initial () input) p)
      (key : Key κ) (state : State) :
    (execution engine hash key (link .simulate code) input fuel state).map read =
      (MergeJoint.history hash key initial terminal state [] [] p).map
        (some ∘ encodeHistory) := by
  rw [execution, link, W.linked_law .simulate input retained (ports engine hash key)
    (C.matches_port key),
    reference_history, PMF.map_comp]

/-- Observation in backend units only. The preceding trace theorem also
retains the full private table and all original public packets. -/
noncomputable def observed (engine : Engine κ n State)
    (hash : Oracle (Message κ) (Tag n) State) (key : Key κ) (image : Code)
    (input : Buffer) (fuel : Nat) (state : State) :=
  ((execution engine hash key image input fuel state).map read).map (fun out =>
    out.bind readCompiled)

theorem Correct.realizes (C : Correct engine hash initial terminal)
    (W : Implements (wire κ n) code space fuel (.initial () input) p)
      (key : Key κ) (state : State) :
    observed engine hash key (link .simulate code) input fuel state =
      ((mergeAttack initial terminal [] p).run (oracle hash key) (state, [])).map some := by
  rw [observed, C.trace W, ← MergeJoint.history_compiled, PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, Option.bind_some, readCompiled_encodeHistory]

/-- Preserve both projections of the joint law, even before final verification. -/
theorem Correct.joint (C : Correct engine hash initial terminal)
    (W : Implements (wire κ n) code space fuel (.initial () input) p)
      (key : Key κ) (state : State) :
    ((execution engine hash key (link .simulate code) input fuel state).map read).map
        (fun out => out.bind readHistory) =
      (MergeJoint.history hash key initial terminal state [] [] p).map some := by
  rw [C.trace W, PMF.map_comp]
  simp only [Function.comp_def, Option.bind_some, readHistory_encodeHistory]

/-- One charged query and its response include the two routing bits.
The end of each message is self-delimiting. -/
def entryCost (entry : Request κ × Tag n) :=
  (queryWire (n := n) (Sum.inl entry.1)).length + n + 1

def limits (κ n space fuel : Nat) : Limits (Request κ) (Tag n) where
  time := uniformTime n κ fuel + 1
  peak := uniformSpace n κ fuel + tableSize n κ fuel + n + 1
  calls := 1
  entry := entryCost
  traffic := space + (fuel * (2 * κ + 2) + 3) + n + 1

private theorem compression_growth (C : Correct engine hash initial terminal)
    (t : Table κ n) (state : State) (q : SimulatorIdealService.Key n κ)
      (out : SimulatorUniform.Reply n κ State × Nat)
    (h : out ∈ (engine.invoke t state (rawQuery q)).support) :
    out.1.table.length ≤ t.length + 1 ∧ out.1.calls.length ≤ 1 ∧
      ∀ call ∈ out.1.calls, call.1.length ≤ t.length := by
  have hs : out.1 ∈ (compressionLaw initial terminal hash t state q).support := by
    rw [← C.law, PMF.mem_support_map_iff]
    exact ⟨out, h, rfl⟩
  rw [← SimulatorUniform.compressionCosted_eq, PMF.mem_support_map_iff] at hs
  obtain ⟨pair, hp, eq⟩ := hs
  have bound := SimulatorUniform.compression_bound initial terminal hash t state q pair hp
  rw [← eq]
  exact ⟨bound.2.1, bound.2.2.1, fun call hc => (bound.2.2.2 call hc).1⟩

private theorem traffic_low {xs : List (Message κ × Tag n)} (total : Nat)
    (len : xs.length ≤ 1) (lengths : ∀ x ∈ xs, x.1.length ≤ total) :
    traffic entryCost (xs.map fun x => (Sum.inl x.1, x.2)) ≤ total * (2 * κ + 2) + 3 + n + 1 := by
  match xs with
  | [] => exact Nat.zero_le _
  | [x] =>
    have hx := lengths x List.mem_cons_self
    simp [traffic, entryCost, queryWire, SimulatorIdealService.hashRequest_length]
    omega
  | _ :: _ :: _ => simp at len

theorem tableSize_mono (n κ : Nat) {m t : Nat} (h : m ≤ t) : tableSize n κ m ≤ tableSize n κ t :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

def Correct.localBounds (C : Correct engine hash initial terminal)
    (key : Key κ) (room total : Nat) :
    LocalBounds (wire κ n) (ports engine hash key .simulate) retained
      (limits κ n room total) room where
  inv remaining s := s.1.length + remaining ≤ total
  idle := by intros; omega
  retained := by
    intro remaining s hs
    have h := tableSize_mono n κ (show s.1.length ≤ total by omega)
    simp only [retained, limits]
    omega
  access := by
    intro remaining s inv caller c m q localSpace ready r hr
    have sl : s.1.length ≤ total := by omega
    have ht := tableSize_mono n κ sl
    have hraw := (packet_length ready).trans localSpace
    cases q with
    | inl req =>
      have run : ports engine hash key .simulate s ((wire κ n).query (.inl req)) =
          (oracle hash key s.2 req).map (directReply s req) := by
        cases req <;> simp [ports, wire, queryWire, direct, SimulatorUniform.decode_blocks]
      rw [run, PMF.mem_support_map_iff] at hr
      obtain ⟨z, _, rfl⟩ := hr
      refine ⟨?_, ?_, ?_, ?_, ?_, z.2, rfl⟩ <;>
        simp only [directReply, limits, retained, traffic, List.map_singleton, List.sum_singleton,
          List.length_singleton, entryCost, wire] at * <;> omega
    | inr q =>
      simp only [ports, wire, queryWire, PMF.mem_support_map_iff] at hr
      obtain ⟨out, ho, rfl⟩ := hr
      obtain ⟨growth, count, lengths⟩ := compression_growth C s.1 s.2.1 q out ho
      have time := (C.time _ _ _ out ho).trans (SimulatorUniform.uniformTime_mono le_rfl le_rfl sl)
      have peak := (C.space _).trans (SimulatorUniform.uniformSpace_mono le_rfl le_rfl sl)
      have hc := traffic_low total count (fun x hx => (lengths x hx).trans sl)
      refine ⟨?_, ?_, ?_, ?_, hc.trans ?_, out.1.value, rfl⟩ <;>
        simp only [lowReply, limits, List.length_map] <;> omega

theorem Correct.resources (C : Correct engine hash initial terminal)
    (W : Implements (wire κ n) code space fuel (.initial () input) p) (key : Key κ) (state : State)
    (out : Option (Completed κ n State))
    (h : out ∈ (execution engine hash key (link .simulate code) input fuel state).support) :
    ∃ f, out = some f ∧ Within (limits κ n space fuel) space fuel f := by
  rw [execution, run_link] at h
  exact W.resources (C.localBounds key space fuel) ([], state, [])
    (by change 0 + fuel ≤ fuel; omega) out h

end Foundation.Symmetric.SecretPrefixMAC.Whole
