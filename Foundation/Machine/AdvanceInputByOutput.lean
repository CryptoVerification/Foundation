module

public import Foundation.Machine.TapeEquivalence
public import Foundation.Machine.TapeMotion

/-!
# Advancing the input head by the output length
-/

@[expose] public section

namespace Machine.AdvanceInputByOutput

/-- Use the other tape's bit block as a physical width counter. Neither
block is rewritten. This positions an input head at the next fixed-width
field without treating a length computation as a machine instruction. -/
def program : Program :=
  [.branch .output 4 1 1, .moveRight .input, .moveRight .output, .jump 0, .halt]

def start (beforeInput beforeOutput : List (Option Bool))
    (field following counter : List Bool) : Configuration :=
  {inputTape := {Tape.ofBits (field ++ following) with left := beforeInput},
   outputTape := {Tape.ofBits counter with left := beforeOutput}}

def finish (beforeInput beforeOutput : List (Option Bool))
    (field following counter : List Bool) : Configuration :=
  {pc := 4, halted := true,
   inputTape := {Tape.ofBits following with left := field.reverse.map some ++ beforeInput},
   outputTape := {left := counter.reverse.map some ++ beforeOutput}}

theorem runs (beforeInput beforeOutput : List (Option Bool))
    (field following counter : List Bool) (hLength : field.length = counter.length) :
    RunsFor program (start beforeInput beforeOutput field following counter)
      (finish beforeInput beforeOutput field following counter) (4 * counter.length + 2) := by
  induction counter generalizing field beforeInput beforeOutput with
  | nil =>
    have empty : field = [] := List.length_eq_zero_iff.mp (by simpa using hLength)
    subst field
    let first := start beforeInput beforeOutput [] following []
    have one : Step program first {first with pc := 4} := by
      simp [Step, successors, next, program, first, start, Tape.ofBits,
        Instruction.next, Configuration.tape]
    have two : Step program {first with pc :=
      4} (finish beforeInput beforeOutput [] following []) := by
      simp [Step, successors, next, program, first, start, finish, Tape.ofBits, Instruction.next]
    exact ((RunsFor.zero _).succ one).succ two
  | cons bit rest ih =>
    cases field with
    | nil => simp at hLength
    | cons value tail =>
      have lengths : tail.length = rest.length := by simpa using hLength
      let first := start beforeInput beforeOutput (value::tail) following (bit::rest)
      let selected := {first with pc := 1}
      let inputMoved := {first with pc := 2, inputTape := first.inputTape.moveRight}
      let outputMoved := {inputMoved with pc := 3, outputTape := inputMoved.outputTape.moveRight}
      have one : Step program first selected := by
        cases bit <;> simp [Step, successors, next, program, first, selected, start, Tape.ofBits,
          Instruction.next, Configuration.tape]
      have two : Step program selected inputMoved := by
        simp [Step, successors, next, program, selected, inputMoved, first, start, Instruction.next,
          Configuration.updateTape, Configuration.advance]
      have three : Step program inputMoved outputMoved := by
        simp [Step, successors, next, program, inputMoved, outputMoved, first, start,
          Instruction.next, Configuration.updateTape, Configuration.advance]
      have four : Step program outputMoved
          (start (some value::beforeInput) (some bit::beforeOutput) tail following rest) := by
        cases tail <;> cases rest <;> cases following <;>
          simp [Step, successors, next, program, outputMoved, inputMoved, first,
            start, Tape.ofBits, Tape.moveRight, Instruction.next]
      have joined := ((((RunsFor.zero _).succ one).succ two).succ three).succ four
      have same : finish (some value::beforeInput) (some bit::beforeOutput) tail following rest =
          finish beforeInput beforeOutput (value::tail) following (bit::rest) := by
        simp [finish, List.reverse_cons, List.map_append, List.append_assoc]
      have result := joined.trans (ih _ _ _ lengths)
      rw [same] at result
      convert result using 1
      simp only [List.length_cons]
      omega

def startAny (input : Tape) (before : List (Option Bool)) (counter : List Bool) : Configuration :=
  {inputTape := input, outputTape := {Tape.ofBits counter with left := before}}

def finishAny (input : Tape) (before : List (Option Bool)) (counter : List Bool) : Configuration :=
  {pc := 4, halted := true, inputTape := (Tape.moveRight^[counter.length]) input,
    outputTape := {left := counter.reverse.map some ++ before}}

theorem runs_any (input : Tape) (before : List (Option Bool)) (counter : List Bool) :
    RunsFor program (startAny input before counter) (finishAny input before counter) (4 *
      counter.length + 2) := by
  induction counter generalizing input before with
  | nil =>
    let first := startAny input before []
    have one : Step program first {first with pc := 4} := by
      simp [Step, successors, next, program, first, startAny, Tape.ofBits,
        Instruction.next, Configuration.tape]
    have two : Step program {first with pc := 4} (finishAny input before []) := by
      simp [Step, successors, next, program, first, startAny, finishAny,
        Tape.ofBits, Instruction.next]
    exact ((RunsFor.zero _).succ one).succ two
  | cons bit rest ih =>
    let first := startAny input before (bit::rest)
    let selected := {first with pc := 1}
    let moved := {first with pc := 2, inputTape := input.moveRight}
    let outputMoved := {moved with pc := 3, outputTape := moved.outputTape.moveRight}
    have one : Step program first selected := by
      cases bit <;> simp [Step, successors, next, program, first, selected, startAny, Tape.ofBits,
        Instruction.next, Configuration.tape]
    have two : Step program selected moved := by
      simp [Step, successors, next, program, selected, moved, first, startAny, Instruction.next,
        Configuration.updateTape, Configuration.advance]
    have three : Step program moved outputMoved := by
      simp [Step, successors, next, program, moved, outputMoved, first, startAny, Instruction.next,
        Configuration.updateTape, Configuration.advance]
    have four : Step program outputMoved (startAny input.moveRight (some bit::before) rest) := by
      cases rest <;> simp [Step, successors, next, program, outputMoved, moved, first,
        startAny, Tape.ofBits, Tape.moveRight, Instruction.next]
    have prefixRun := ((((RunsFor.zero _).succ one).succ two).succ three).succ four
    have same : finishAny input.moveRight (some bit::before) rest =
      finishAny input before (bit::rest) := by
      simp [finishAny, Function.iterate_succ_apply, List.reverse_cons,
        List.map_append, List.append_assoc]
    have result := prefixRun.trans (ih input.moveRight (some bit::before))
    rw [same] at result
    convert result using 1
    simp only [List.length_cons]
    omega

/-- Advance by the counter length, including any blank cells inside the field. -/
theorem runs_cells (before beforeOutput rest field : List (Option Bool))
    (counter : List Bool) (hLength : field.length = counter.length) :
    RunsFor program
      ({inputTape := Tape.ofCells (field ++ rest) before,
        outputTape := {Tape.ofBits counter with left := beforeOutput}} : Configuration)
      ({pc := 4, halted := true, inputTape := Tape.ofCells rest (field.reverse ++ before),
        outputTape := {left := counter.reverse.map some ++ beforeOutput}} : Configuration)
      (4 * counter.length + 2) := by
  have run := runs_any (Tape.ofCells (field ++ rest) before) beforeOutput counter
  dsimp only [startAny, finishAny] at run
  rw [← hLength, Tape.iterate_moveRight_ofCells] at run
  simpa only [hLength] using run

/-- Scan a fixed-width bit field, preserving all following cells and separators. -/
theorem runs_bits (before beforeOutput rest : List (Option Bool))
    (field counter : List Bool) (hLength : field.length = counter.length) :
    RunsFor program
      ({inputTape := Tape.ofCells (field.map some ++ rest) before,
        outputTape := {Tape.ofBits counter with left := beforeOutput}} : Configuration)
      ({pc := 4, halted := true, inputTape := Tape.ofCells rest (field.reverse.map some ++ before),
        outputTape := {left := counter.reverse.map some ++ beforeOutput}} : Configuration)
      (4 * counter.length + 2) := by
  simpa only [List.map_reverse] using
    runs_cells before beforeOutput rest (field.map some) counter (by simpa using hLength)

theorem no_randomBit (tape : TapeId) : Instruction.randomBit tape ∉ program := by simp [program]

end Machine.AdvanceInputByOutput
