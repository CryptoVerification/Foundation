module

public import Foundation.Oracle.LeftBlankRewind

/-!
# Seeking the right blank of a contiguous field

Scan a contiguous field rightwards and cross its blank boundary by one
actual right movement. No cells are written or normalized.
-/

@[expose] public section

variable {State : Type*}

namespace CryptoOracle.Interactive.RightBlankSeek
open Machine Foundation.Probability TimedExecution

def body (id : TapeId) : Code :=
  [.native (.branch id 3 1 1), .native (.moveRight id), .native (.jump 0), .native (.moveRight id)]
def code (id : TapeId) (tail : Code) : Code := CodeRelocation.host (body id) tail

theorem body_length (id : TapeId) : (body id).length = 4 := rfl

theorem cell_run (oracle : BitOracle State) (state : State)
    (trace : List (List Bool × List Bool)) (id : TapeId) (tail : Code)
    (bit : Bool) (left cells : List (Option Bool)) (other : Tape) :
    TimedExecution.eval (Reification.timedStep (code id tail) oracle) 3
      (NativeCode.frame state trace (LeftBlankRewind.put id (FixedWidthCopy.frontier left
            (some bit :: cells)) other)) =
      PMF.pure (NativeCode.frame state trace (LeftBlankRewind.put id
          (FixedWidthCopy.frontier (some bit :: left) cells) other)) := by
  cases id <;> cases bit <;> cases cells <;>
    simp [code, body, LeftBlankRewind.put, CodeRelocation.host, NativeCode.frame,
      TimedExecution.eval,
      Reification.timedStep, Reification.terminal, Reification.perform, Reification.action,
      transition, Machine.Instruction.next, Machine.Configuration.advance,
      Machine.Configuration.updateTape, Machine.Configuration.tape, FixedWidthCopy.frontier,
      Tape.ofCells, Tape.moveRight]

theorem run (oracle : BitOracle State) (state : State)
    (trace : List (List Bool × List Bool)) (id : TapeId) (tail : Code)
    (bits : List Bool) (left right : List (Option Bool)) (other : Tape) :
    TimedExecution.eval (Reification.timedStep (code id tail) oracle) (3 * bits.length + 2)
      (NativeCode.frame state trace (LeftBlankRewind.put id (FixedWidthCopy.frontier left
            (bits.map some ++ none :: right)) other)) =
      PMF.pure (CodeRelocation.frame 4
        (NativeCode.frame state trace (LeftBlankRewind.put id (FixedWidthCopy.frontier
              (none :: bits.reverse.map some ++ left) right) other))) := by
  induction bits generalizing left with
  | nil =>
      cases id <;> cases right <;>
        simp [code, body, LeftBlankRewind.put, CodeRelocation.host,
          NativeCode.frame, TimedExecution.eval,
          Reification.timedStep, Reification.terminal, Reification.perform, Reification.action,
          transition, Machine.Instruction.next, Machine.Configuration.advance,
          Machine.Configuration.updateTape, Machine.Configuration.tape, FixedWidthCopy.frontier,
          Tape.ofCells, Tape.moveRight, CodeRelocation.frame, CodeRelocation.control,
          Machine.Configuration.rebasePc]
  | cons bit rest ih =>
      rw [show 3 * (bit :: rest).length + 2 = 3 + (3 * rest.length + 2) from by simp; omega,
        TimedExecution.eval_add]
      simp only [List.map_cons, List.cons_append]
      rw [cell_run, PMF.pure_bind, ih]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

theorem body_native (id : TapeId) : ∀ op ∈ body id, ∃ native, op = .native native := by
  intro op hm
  simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

end CryptoOracle.Interactive.RightBlankSeek
