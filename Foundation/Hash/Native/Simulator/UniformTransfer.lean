module

public import Foundation.Hash.Native.Simulator.UniformControl

/-!
# Exact execution of stack transfers

Exact stack loop executions, including synchronized public-input parsing,
fresh-bit generation, message construction and native request preparation.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Stack
variable (oracle : BitOracle State) (state : State) (trace : History) (table : Rows)
local notation "rr" => TimedExecution.eval (tick oracle)
local notation "work" => Runtime.work state trace table

theorem compare_run (test : Test) (left right : BitsStack) (ok : Bool)
    (h : left.length = right.length) :
    rr (left.length + 1) (work (.compare test left right ok)) =
      PMF.pure (work (compared table test (ok && decide (left = right)))) := by
  induction left generalizing right ok with
  | nil =>
      cases right with
      | nil => simp [TimedExecution.eval, tick]
      | cons => simp at h
  | cons l left ih =>
      cases right with
      | nil => simp at h
      | cons r right =>
          have he : left.length = right.length := Nat.succ.inj h
          rw [List.length_cons, TimedExecution.eval, tick, PMF.pure_bind, ih right _ he]
          have hb : ((ok && l == r) && decide (left = right)) =
            (ok && decide (l :: left = r :: right)) := by
            by_cases hl : l = r
            · subst r
              simp
            · simp [hl, beq_eq_false_iff_ne.mpr hl]
          rw [hb]

theorem digest_run (initial terminal target rest iv acc : BitsStack) (marker : Bool)
    (hl : initial.length = target.length) :
    rr (initial.length + 1) (work (.digest initial terminal (target ++ marker :: rest) iv acc)) =
      PMF.pure (work (.payload terminal rest (initial.reverse ++ iv) (target.reverse ++
            acc) marker [] [])) := by
  induction initial generalizing target iv acc with
  | nil =>
      cases target with
      | nil => simp [TimedExecution.eval, tick]
      | cons => simp at hl
  | cons b bits ih =>
      cases target with
      | nil => simp at hl
      | cons v tail =>
          rw [List.length_cons, List.cons_append, TimedExecution.eval, tick, PMF.pure_bind,
            ih tail _ _ (Nat.succ.inj hl)]
          simp [List.reverse_cons, List.append_assoc]

theorem payload_run (terminal block iv target suffix acc : BitsStack) (marker : Bool)
    (hl : terminal.length = block.length) :
    rr (terminal.length + 1) (work (.payload terminal (block ++
          [false]) iv target marker suffix acc)) =
      PMF.pure (work (.lookup ⟨iv, terminal.reverse ++ suffix,
        ⟨target, marker, block.reverse ++ acc⟩⟩ table)) := by
  induction terminal generalizing block suffix acc with
  | nil =>
      cases block with
      | nil => simp [TimedExecution.eval, tick]
      | cons => simp at hl
  | cons b bits ih =>
      cases block with
      | nil => simp at hl
      | cons v tail =>
          rw [List.length_cons, List.cons_append, TimedExecution.eval, tick, PMF.pure_bind,
            ih tail _ _ (Nat.succ.inj hl)]
          simp [List.reverse_cons, List.append_assoc]

theorem begin_run (initial : Bits n) (terminal : Bits κ) (query : Key n κ) :
    rr (n + 1 + (κ + 1)) (begin initial.toList terminal.toList table state trace (rawQuery query)) =
      PMF.pure (work (.lookup (context initial terminal query) table)) := by
  have hd := digest_run oracle state trace table initial.toList terminal.toList query.1.toList
    (query.2.2.toList ++ [false]) [] [] query.2.1 (by simp)
  have hp := payload_run oracle state trace table terminal.toList query.2.2.toList
    initial.toList.reverse
    query.1.toList.reverse [] [] query.2.1 (by simp)
  simp only [Bits.length_toList, List.append_nil] at hd hp
  simp only [begin, rawQuery, compressionPacket, List.append_assoc, List.cons_append]
  rw [eval_add, hd, PMF.pure_bind, hp]
  rfl

theorem emit_run (rev acc : BitsStack) :
    rr (rev.length + 1) (work (.emit rev acc)) =
      PMF.pure (work (.done (rev.reverse ++ acc))) := by
  induction rev generalizing acc with
  | nil => simp [TimedExecution.eval, tick]
  | cons b rev ih =>
      rw [List.length_cons, TimedExecution.eval, tick, PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem read_run (ctx : Context) (bits rev : BitsStack) :
    rr (bits.length + 1) (work (.read ctx (Machine.Tape.ofPacket bits) rev)) =
      PMF.pure (work (.insert ctx (bits.reverse ++ rev))) := by
  induction bits generalizing rev with
  | nil => simp [TimedExecution.eval, tick, Machine.Tape.ofPacket, Tape.ofCells]
  | cons b bits ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (work (.read ctx (Machine.Tape.ofPacket bits) (b :: rev)))).bind _ = _
      rw [PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem draw_run (ctx : Context) (timer rev : BitsStack) (width : Nat) (hl : timer.length = width) :
    rr (width + 1) (work (.draw ctx timer rev)) =
      (uniform (Bits width)).map (fun bits => work (.insert ctx (bits.toList.reverse ++ rev))) := by
  induction width generalizing timer rev with
  | zero =>
      have h : timer = [] := List.length_eq_zero_iff.mp hl
      subst timer
      simp [TimedExecution.eval, tick, Bits.toList, PMF.map_const, Function.const_def]
  | succ width ih =>
      cases timer with
      | nil => simp at hl
      | cons b timer =>
          rw [TimedExecution.eval, tick, PMF.bind_map, ← uniform_bits_cons, PMF.map_bind]
          simp only [Function.comp_def, ih timer _ (Nat.succ.inj hl), PMF.map_comp]
          congr 1
          funext bit
          congr 1
          funext bits
          simp [Bits.toList, List.ofFn_succ, List.reverse_cons, List.append_assoc]

theorem prepare_run (ctx : Context) (bits acc : BitsStack) :
    rr (bits.length + 1) (work (.prepare ctx bits acc)) =
      PMF.pure (work (.write ctx (bits.reverse ++ acc) {})) := by
  induction bits generalizing acc with
  | nil => simp [TimedExecution.eval, tick]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval, tick, PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem write_run (ctx : Context) (bits : BitsStack) (output : Tape) :
    rr (bits.length + 1) (work (.write ctx bits output)) =
      PMF.pure (.call table ctx (NativeCode.frame state trace
        { outputTape := FixedWidthCopy.frontier output.left (bits.reverse.map some ++
              output.current :: output.right) })) := by
  induction bits generalizing output with
  | nil =>
      cases output
      simp [TimedExecution.eval, tick, FixedWidthCopy.frontier, Tape.ofCells]
  | cons bit bits ih =>
      rw [List.length_cons, TimedExecution.eval, tick, PMF.pure_bind, ih]
      simp [push, List.reverse_cons, List.append_assoc]

theorem prepare_call (ctx : Context) (bits : BitsStack) :
    rr (2 * bits.length + 2) (work (.prepare ctx bits [])) =
      PMF.pure (.call table ctx (NativeCode.frame state trace (hashStart {} bits))) := by
  rw [show 2 * bits.length + 2 = (bits.length + 1) + (bits.reverse.length + 1)
      by rw [List.length_reverse]; omega, eval_add, prepare_run, PMF.pure_bind, List.append_nil,
    write_run, List.reverse_reverse]
  rfl

private def duplicate (b : Bool) := [true, b]

private theorem delimit (bits : List Bool) :
    bits.flatMap duplicate ++ [false] = FiniteBitEncoding.delimit bits := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
      rw [List.flatMap_cons, List.append_assoc, ih]
      rfl

private theorem prepend_run (ctx : Context) (previous : BitsStack) (fuel : Rows)
    (rev message : BitsStack) :
    rr (rev.length + 1) (work (.prepend ctx previous fuel rev message)) =
      PMF.pure (work (checkInitial ctx previous fuel
          (true :: (rev.reverse.flatMap duplicate ++ message)))) := by
  induction rev generalizing message with
  | nil => simp [TimedExecution.eval, tick]
  | cons bit rest ih =>
      rw [List.length_cons, TimedExecution.eval, tick, PMF.pure_bind, ih]
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc, duplicate]

theorem prepend_block (ctx : Context) (previous : BitsStack) (fuel : Rows)
    (block : Bits κ) (message : List (Bits κ)) :
    rr (κ + 1) (work (.prepend ctx previous fuel block.toList.reverse
        (false :: hashRequest message))) =
      PMF.pure (work (checkInitial ctx previous fuel (hashRequest (block :: message)))) := by
  have h := prepend_run oracle state trace table ctx previous fuel block.toList.reverse
    (false :: hashRequest message)
  rw [List.length_reverse, Bits.length_toList, List.reverse_reverse] at h
  have he : block.toList.flatMap duplicate ++ false :: hashRequest message =
      FiniteBitEncoding.delimit block.toList ++ hashRequest message := by
    rw [← delimit, List.append_assoc]
    rfl
  rw [he] at h
  exact h

end Stack
end Foundation.Hash.Native.SimulatorUniform
