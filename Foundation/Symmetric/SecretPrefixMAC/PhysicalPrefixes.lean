module

public import Foundation.Symmetric.SecretPrefixMAC.Physical

/-!
# Reachable prefixes of the loaded MAC device

Reachability for the loaded device itself. Every supported response
preserves the row representation and leaves a typed caller continuation.
The controller can therefore reuse the current rows at every service entry.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole.Physical

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
open SimulatorUniform (uniformTime uniformSpace)
open SimulatorIdealService (bitOracle)
open MergeJoint.Storage (ROM)
set_option maxHeartbeats 800000

section Prefix
variable {κ n : Nat} (initial : Bits n) (terminal : Bits κ) (key : Key κ)
  {code : Code} {room fuel : Nat} {start : Frame} {p : PublicAttack κ n}
  {t : Nat} {frame : Frame} {mem : Memory κ n}

/-- Pull a physical prefix back along the representation map, keeping
the caller frame, remaining fuel, and actual private state. The proof is
by prefix induction, independently of the final output law. -/
theorem reached_store (impl : Implements (wire κ n) code room fuel start p)
    (s₀ : Saved κ n (ROM κ n))
    (path : Reached code (device initial.toList terminal.toList key .simulate)
      fuel start (store s₀) t frame mem) :
    ∃ st, mem = store st ∧
      Reached code (ports (controller initial terminal) RandomOracle.oracle key .simulate)
        fuel start s₀ t frame st ∧
      ∃ rest, Implements (wire κ n) code room t frame rest := by
  induction path with
  | start => exact ⟨s₀, rfl, .start, _, impl⟩
  | localStep prev step ih =>
    obtain ⟨st, rfl, prior, rest, hw⟩ := ih
    refine ⟨st, rfl, .localStep prior step, ?_⟩
    cases hw with
    | localStep _ ready tail =>
      rw [step, Transition.deterministic.injEq] at ready
      rw [ready]
      exact ⟨_, tail⟩
    | _ => simp_all
  | coin prev step b ih =>
    obtain ⟨st, rfl, prior, rest, hw⟩ := ih
    refine ⟨st, rfl, .coin prior step b, ?_⟩
    cases hw with
    | coin _ ready tail =>
      rw [step, Transition.random.injEq] at ready
      rw [ready.1, ready.2]
      exact ⟨_, tail b⟩
    | _ => simp_all
  | @response t c s machine raw r prev step reply ih =>
    obtain ⟨st, rfl, prior, rest, hw⟩ := ih
    obtain ⟨q, rfl⟩ := hw.packet step
    change r ∈ (device initial.toList terminal.toList key .simulate (store st)
      (queryWire q)).support at reply
    rw [device_step, PMF.mem_support_map_iff] at reply
    obtain ⟨answer, supported, rfl⟩ := reply
    refine ⟨answer.state, rfl, .response prior step supported, ?_⟩
    obtain ⟨value, hv⟩ := ((controller_correct initial terminal).matches_port key).response
      st q answer supported
    cases hw with
    | query _ ready tail =>
      rw [step, Transition.oracleCall.injEq, List.cons.injEq] at ready
      simp only [Reply.relabel, ready.1, ready.2.2, hv]
      exact ⟨_, tail value⟩
    | _ => simp_all

end Prefix

variable {s : Settings} (p : Profile s) {F : InstanceFamily (source s)}
  {A : AdversaryFamily (source s) F} (w : (sourceRuntime p).Witness F A)
  {i : Nat} {key : Key (s.κ i)} {t : Nat} {frame : Frame}
  {mem : Memory (s.κ i) (s.n i)}

/-- A supported prefix of the linked image with raw rows in memory.
This predicate imposes no typing or row-validity premise. -/
def Active (image : Code) (i : Nat) (key : Key (s.κ i)) (t : Nat) (frame : Frame)
    (mem : Memory (s.κ i) (s.n i)) : Prop :=
  ∃ v code, load image = some (v, code) ∧ Reached code
    (device (s.initial i).toList (s.terminal i).toList key v)
    (p.fuel i) (.initial () (input i)) ([], [], []) t frame mem

theorem active_preimage
    (path : Active p ((wholeReduction p).mapWitness F A w).code i key t frame mem) :
    ∃ st, mem = store st ∧
      Whole.Active p ((wholeReduction p).mapWitness F A w).code i key t frame st := by
  obtain ⟨v, code, he, path⟩ := path
  rw [code_eq, load_link, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨st, eq, prior, _⟩ := reached_store (s.initial i) (s.terminal i) key
    (w.realizes.1 i) ([], [], []) path
  exact ⟨st, eq, .simulate, w.code, load_link _ _, prior⟩

theorem active_decode
    (path : Active p ((wholeReduction p).mapWitness F A w).code i key t frame mem) :
    store (decode mem) = mem ∧
      Whole.Active p ((wholeReduction p).mapWitness F A w).code i key t frame (decode mem) := by
  obtain ⟨st, rfl, prior⟩ := active_preimage p w path
  rw [decode_store]
  exact ⟨rfl, prior⟩

open SimulatorUniform.Stack (measureRows rows)

/-- Count the actual key, marker, result and row separator cells. -/
theorem row_cells {κ n : Nat} (table : MergeJoint.Table κ n) :
    measureRows (· + ·) (rows table) = (2 * n + κ + 2) * table.length := by
  induction table with
  | nil => rfl
  | cons e table ih =>
    change measureRows (· + ·) (SimulatorUniform.Stack.rowBits e :: rows table) = _
    simp only [measureRows, SimulatorUniform.Stack.Row.measure, SimulatorUniform.Stack.rowBits,
      SimulatorUniform.Stack.RawKey.measure, SimulatorUniform.Stack.keyBits,
      List.length_reverse, Bits.length_toList, List.length_cons, Nat.mul_succ, ih]
    omega

theorem active_rows
    (path : Active p ((wholeReduction p).mapWitness F A w).code i key t frame mem) :
    measureRows (· + ·) mem.1 = (2 * s.n i + s.κ i + 2) * mem.1.length ∧
      measureRows (· + ·) mem.1 ≤ size mem ∧
      mem.1.length + t ≤ p.fuel i := by
  obtain ⟨st, rfl, prior⟩ := active_preimage p w path
  have h := (Whole.active_inv p w prior).2
  have len : (store st).1.length = st.1.length := by simp [store, rows]
  rw [len, size_store]
  refine ⟨row_cells st.1, ?_, h⟩
  change measureRows (· + ·) (rows st.1) ≤ tableSize (s.n i) (s.κ i) st.1.length
  rw [row_cells, tableSize]
  exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_succ _)

theorem active_space
    (path : Active p ((wholeReduction p).mapWitness F A w).code i key t frame mem) :
    localSize frame + size mem ≤ workSpace p i ∧
      localSize frame + measureRows (· + ·) mem.1 ≤ workSpace p i := by
  have cells := (active_rows p w path).2.1
  obtain ⟨st, rfl, prior⟩ := active_preimage p w path
  have room := Whole.active_space p w prior
  rw [retained_length, ← size_store] at room
  exact ⟨room, (Nat.add_le_add_left cells _).trans room⟩

/-- The direct hash and signature ports preserve the rows. Their
reservation includes the reply until the caller starts loading it. -/
theorem active_direct {sign : Bool} {raw : Buffer}
    (path : Active p ((wholeReduction p).mapWitness F A w).code i key t frame mem)
    (r : Receipt (s.κ i) (s.n i))
    (hr : r ∈ (device (s.initial i).toList (s.terminal i).toList key .simulate
      mem (false :: sign :: raw)).support) :
    r.state.1 = mem.1 ∧ r.response.length = s.n i ∧ r.time = 1 ∧
      measureRows (· + ·) r.state.1 + r.response.length + 1 ≤ r.peak ∧
      localSize frame + r.peak ≤ workSpace p i := by
  rw [device, PMF.mem_support_map_iff] at hr
  obtain ⟨a, _, rfl⟩ := hr
  obtain ⟨_, cells, count⟩ := active_rows p w path
  obtain ⟨⟨_, impl⟩, _⟩ := Whole.active_inv p w (active_decode p w path).2
  have sized : size mem ≤ tableSize (s.n i) (s.κ i) (p.fuel i) :=
    tableSize_mono _ _ (by omega)
  simp only [Bits.length_toList, true_and]
  refine ⟨by omega, Nat.add_le_add impl.frame_bound ?_⟩
  simp only [allowance, limits]
  omega

/-- The physical controller starts on precisely the rows in memory.
Even a nested oracle transfer retains the suspended caller. -/
theorem active_stack {m : Machine.Configuration} {raw : Buffer}
    (path : Active p ((wholeReduction p).mapWitness F A w).code i key t frame mem)
    (ready : transition w.code frame = .oracleCall m (false :: true :: raw))
    (elapsed : Nat) (within : elapsed ≤ uniformTime (s.n i) (s.κ i) mem.1.length)
    (runtime : SimulatorUniform.Stack.Runtime (ROM (s.κ i) (s.n i)))
    (hr : runtime ∈ (TimedExecution.eval
      (SimulatorUniform.Stack.tick (bitOracle (n := s.n i) (κ := s.κ i) RandomOracle.oracle))
      elapsed (SimulatorUniform.Stack.begin (s.initial i).toList (s.terminal i).toList
        mem.1 mem.2.1 [] raw)).support) :
    SimulatorUniform.Stack.cells runtime ≤ uniformSpace (s.n i) (s.κ i) mem.1.length ∧
      localSize frame + SimulatorUniform.Stack.cells runtime ≤ workSpace p i := by
  obtain ⟨st, rfl, prior⟩ := active_preimage p w path
  have len : (store st).1.length = st.1.length := by simp [store, rows]
  rw [len] at within ⊢
  exact Whole.active_stack p w prior ready elapsed within runtime hr

end Foundation.Symmetric.SecretPrefixMAC.Whole.Physical
