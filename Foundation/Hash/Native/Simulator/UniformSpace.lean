module

public import Foundation.Hash.Native.Simulator.UniformExtent

/-!
# Storage at each step of the uniform simulator

Physical storage at every elapsed time. The retained payload of a
foreign capability is abstract. Its transcript, request and response buffers
are charged, including each saved pair of pointers into the history.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}

namespace Stack

def cells : Runtime State → Nat
  | .work _ trace table cmd =>
      1 + SourceStorage.traceCells trace + 2 * trace.length +
        measureRows (· + ·) table + cmd.measure (· + ·)
  | .call table ctx frame =>
      1 + SourceStorage.cells (fun _ => 0) frame + 2 * frame.reverseTrace.length +
        ConfigurationEncoding.pc frame.control + measureRows (· + ·) table + ctx.measure (· + ·)

private theorem rows_length (table : Rows) : table.length ≤ measureRows max table := by
  induction table with
  | nil => exact le_rfl
  | cons row table ih =>
      rw [List.length_cons, measureRows]
      exact (Nat.succ_le_succ ih).trans (le_max_right _ _)

private theorem rows_cells_aux (table : Rows) (b : Nat) (h : measureRows max table ≤ b) :
    measureRows (· + ·) table ≤ (4 * b + 1) * table.length := by
  induction table with
  | nil => exact Nat.zero_le _
  | cons row table ih =>
      simp only [measureRows, Row.measure, RawKey.measure, max_le_iff] at h
      have ht := ih (by omega)
      simp only [measureRows, Row.measure, RawKey.measure, List.length_cons, Nat.mul_succ]
      omega

theorem rows_cells (table : Rows) (b : Nat) (h : measureRows max table ≤ b) :
    measureRows (· + ·) table ≤ 4 * (b * b) + b := by
  have ht := (rows_cells_aux table b h).trans
    (Nat.mul_le_mul_left _ ((rows_length table).trans h))
  rwa [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at ht

private theorem test_cells (test : Test) (b : Nat) (h : test.measure max ≤ b) :
    test.measure (· + ·) ≤ 8 * (b * b) + 20 * b := by
  cases test
  all_goals simp only [Test.measure, Context.measure, RawKey.measure,
    Row.measure, max_le_iff] at h ⊢
  case' target ctx row rest => have hr := rows_cells rest b (by omega)
  case' block ctx value rest => have hr := rows_cells rest b (by omega)
  case' initial ctx target fuel message => have hf := rows_cells fuel b (by omega)
  case' previous ctx target fuel message key rest =>
    have hf := rows_cells fuel b (by omega)
    have hr := rows_cells rest b (by omega)
  all_goals omega

private theorem command_cells (cmd : Command) (b : Nat) (h : cmd.measure max ≤ b) :
    cmd.measure (· + ·) ≤ 8 * (b * b) + 24 * b := by
  cases cmd
  all_goals simp only [Command.measure, Context.measure, RawKey.measure, max_le_iff] at h ⊢
  case' lookup ctx cursor => have hr := rows_cells cursor b (by omega)
  case' compare test left right equal => have ht := test_cells test b (by omega)
  case' search ctx target fuel message cursor =>
    have hf := rows_cells fuel b (by omega)
    have hr := rows_cells cursor b (by omega)
  case' prepend ctx previous fuel block message => have hf := rows_cells fuel b (by omega)
  all_goals omega

theorem cells_bound (runtime : Runtime State) (b : Nat) (h : extent runtime ≤ b) :
    cells runtime ≤ 1024 * (b + 1) * (b + 1) := by
  cases runtime with
  | work state trace table cmd =>
      simp only [extent, max_le_iff] at h
      have ht := (ControllerExtent.trace_length trace).trans h.1
      have hs := (ControllerExtent.trace_cells_cap trace b h.1).trans (Nat.mul_le_mul_left _ ht)
      have hr := rows_cells table b h.2.1
      have hc := command_cells cmd b h.2.2
      rw [cells]
      nlinarith
  | call table ctx frame =>
      simp only [extent, NativePacketComponent.Resources.frameSize, max_le_iff] at h
      have hp := h.1.2.1
      have he := h.1.2.2
      have hf := ControllerExtent.frame_cells (fun _ => 0) frame
      have hq := Nat.pow_le_pow_left he 2
      have ht := ControllerExtent.trace_length frame.reverseTrace
      have hr := rows_cells table b h.2.1
      have hc : ctx.measure (· + ·) ≤ 5 * b := by
        have hk := h.2.2
        simp only [Context.measure, RawKey.measure, max_le_iff] at hk ⊢
        omega
      simp only [ControllerExtent.frameExtent, max_le_iff] at he
      rw [cells]
      nlinarith

theorem rows_extent (table : Table n κ) : measureRows max (rows table) ≤
    n + κ + table.length + 1 := by
  induction table with
  | nil => exact Nat.zero_le _
  | cons row table ih =>
      change measureRows max (rowBits row :: rows table) ≤ _
      simp only [measureRows, Row.measure, rowBits, RawKey.measure, keyBits,
        List.length_reverse, Bits.length_toList, List.length_cons, max_le_iff]
      omega

theorem start_extent (initial : Bits n) (terminal : Bits κ) (table : Table n κ)
    (state : State) (trace : History) (query : Key n κ) :
    extent (begin initial.toList terminal.toList (rows table) state trace (rawQuery query)) ≤
      n + κ + table.length + 3 + ControllerExtent.traceExtent trace := by
  have ht := rows_extent table
  simp only [extent, begin, Command.measure, rawQuery, Bits.length_toList, List.length_append,
    compressionPacket_length, List.length_cons, List.length_nil, max_le_iff]
  omega

end Stack

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (table : Table n κ) (state : State) (query : Key n κ)

/-- The raw input, all retained rows and cursors, and all intermediary
native call tapes and history buffers are included in this estimate. -/
theorem uniformCompression_space (elapsed : Nat) (within : elapsed ≤ uniformTime n κ table.length)
    (runtime : Stack.Runtime State)
    (hs : runtime ∈ (TimedExecution.eval (Stack.tick (bitOracle ideal)) elapsed
      (Stack.begin initial.toList terminal.toList (Stack.rows table) state []
            (rawQuery query))).support) :
    Stack.cells runtime ≤ uniformSpace n κ table.length := by
  refine Stack.cells_bound runtime _ ?_
  have h := ResourceGrowth.prefix_bound (Stack.tick (bitOracle ideal)) Stack.extent (n + 5)
    (Stack.tick_growth ideal) _ elapsed within _ runtime hs
  have hi := Stack.start_extent initial terminal table state [] query
  rw [ControllerExtent.traceExtent, Nat.add_zero] at hi
  exact h.trans (Nat.add_le_add_right hi _)

end Foundation.Hash.Native.SimulatorUniform
