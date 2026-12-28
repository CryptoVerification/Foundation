module

public import Foundation.Machine.BlankPadding
public import Foundation.Machine.Choose.SecondRangeCheck

/-!
# Rewinding the first field of a message choice
-/

@[expose] public section

namespace Machine.ChooseFirstFieldRewind

/-- From the second range decision, rewind four marked response cells per
stored modulus bit. The input head then points at the first candidate and
the output head points at the first modulus bit. The decision cell remains
on the input tape. -/
def program : Program :=
  [.moveLeft .input,
   .moveLeft .output,
   .branch .output 8 3 3,
   .moveLeft .input,
   .moveLeft .input,
   .moveLeft .input,
   .moveLeft .input,
   .jump 1,
   .moveRight .output,
   .halt]

def loop (input output : Tape) : Configuration :=
  { pc := 1, inputTape := input, outputTape := output }

def finish (input output : Tape) : Configuration :=
  { pc := 9, inputTape := input,
    outputTape := output.moveLeft.moveRight, halted := true }

private def moveLeftFour (t : Tape) : Tape :=
  t.moveLeft.moveLeft.moveLeft.moveLeft

theorem enter (input output : Tape) :
    evalConfigWithin program (Configuration.ofTapes input output) 1 =
      PMF.pure (loop input.moveLeft output) := by
  simp [evalConfigWithin, stepPMF, next, program, Configuration.ofTapes, loop,
    Instruction.next, Configuration.advance, Configuration.updateTape]

private theorem cycle (input output : Tape) (bit : Bool)
    (hBit : output.moveLeft.current = some bit) :
    evalConfigWithin program (loop input output) 7 =
      PMF.pure (loop (moveLeftFour input) output.moveLeft) := by
  cases bit <;>
    simp [evalConfigWithin, stepPMF, next, program, loop,
      moveLeftFour, hBit, Instruction.next, Configuration.advance,
      Configuration.updateTape, Configuration.tape, PMF.pure_bind]

theorem stop (input output : Tape)
    (hBlank : output.moveLeft.current = none) :
    evalConfigWithin program (loop input output) 4 =
      PMF.pure (finish input output) := by
  simp [evalConfigWithin, stepPMF, next, program, loop, finish,
    hBlank, Instruction.next, Configuration.advance,
    Configuration.updateTape, Configuration.tape, PMF.pure_bind]

/-- Any finite output prefix eventually reaches a blank. This is an
operational bound, including malformed and prematurely blank tapes. -/
theorem loop_any (input output : Tape) :
    ∃ final, final.halted = true ∧
      evalConfigWithin program (loop input output)
        (7 * output.left.length + 4) = PMF.pure final := by
  cases hLeft : output.left with
  | nil =>
      refine ⟨finish input output, rfl, ?_⟩
      simpa [hLeft, Tape.moveLeft] using
        stop input output (by simp [Tape.moveLeft, hLeft])
  | cons cell rest =>
      cases cell with
      | none =>
          refine ⟨finish input output, rfl, ?_⟩
          have hBlank : output.moveLeft.current = none := by
            simp [Tape.moveLeft, hLeft]
          have hStop := stop input output hBlank
          have hBudget : 7 * output.left.length + 4 =
              4 + 7 * output.left.length := by omega
          simp only [hLeft] at hBudget
          rw [hBudget, evalConfigWithin_add, hStop, PMF.pure_bind]
          exact evalConfigWithin_of_halted program _ _ rfl
      | some bit =>
          let nextInput := moveLeftFour input
          let nextOutput := output.moveLeft
          obtain ⟨final, hHalt, hEval⟩ := loop_any nextInput nextOutput
          refine ⟨final, hHalt, ?_⟩
          have hCycle := cycle input output bit (by simp [Tape.moveLeft, hLeft])
          have hLength : nextOutput.left.length = rest.length := by
            simp [nextOutput, Tape.moveLeft, hLeft]
          have hBudget : 7 * output.left.length + 4 =
              7 + (7 * nextOutput.left.length + 4) := by
            simp only [hLeft, List.length_cons, hLength]
            omega
          simp only [hLeft] at hBudget
          rw [hBudget, evalConfigWithin_add, hCycle, PMF.pure_bind]
          exact hEval
termination_by output.left.length
decreasing_by simp [Tape.moveLeft, hLeft]

theorem runs_any (input output : Tape) :
    ∃ final used, used ≤ 7 * output.left.length + 5 ∧
      RunsFor program (Configuration.ofTapes input output) final used ∧
      final.halted = true := by
  obtain ⟨final, hHalt, hEval⟩ := loop_any input.moveLeft output
  have hFull : evalConfigWithin program (Configuration.ofTapes input output)
      (7 * output.left.length + 5) = PMF.pure final := by
    have hBudget : 7 * output.left.length + 5 =
        1 + (7 * output.left.length + 4) := by omega
    rw [hBudget, evalConfigWithin_add, enter, PMF.pure_bind]
    exact hEval
  have hSupport : final ∈
      (evalConfigWithin program (Configuration.ofTapes input output)
        (7 * output.left.length + 5)).support := by
    rw [hFull]
    simp
  obtain ⟨used, hUsed, run⟩ :=
    ((mem_support_evalConfigWithin_iff _ _ _ _).mp hSupport).toRunsFor_le
  exact ⟨final, used, hUsed, run, hHalt⟩

theorem no_randomBit (tape : TapeId) :
    Instruction.randomBit tape ∉ program := by
  cases tape <;> decide

theorem haltsWithin (raw : List Bool) :
    HaltsWithin program raw (7 * (raw.length + 1) + 5) := by
  obtain ⟨finish, used, hUsed, run, hHalt⟩ :=
    runs_any (Tape.ofBits raw) ({} : Tape)
  have hInitial : Configuration.initial raw =
      Configuration.ofTapes (Tape.ofBits raw) ({} : Tape) := by
    cases raw <;> rfl
  rw [← hInitial] at run
  have hUsedFive : used ≤ 5 := by simpa using hUsed
  exact run.haltsFrom_of_no_randomBit hHalt no_randomBit
    (by omega)

theorem polynomialTime : PolynomialTime program :=
  ⟨fun length => 7 * (length + 1) + 5,
    ((PolynomiallyBounded.const 7).mul
      (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))).add
        (PolynomiallyBounded.const 5), haltsWithin⟩

private theorem marked_length (bits : List Bool) :
    (DelimitedTapeComparison.marked bits).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih => simp [DelimitedTapeComparison.marked, ih]; omega

/-- With a contiguous stored modulus prefix, the loop takes exactly one
cycle per modulus bit, independently of those bits' values. -/
private theorem eval_matching_left (input output : Tape) (reversed : List Bool)
    (hLeft : output.left = reversed.map some) :
    evalConfigWithin program (loop input output) (7 * reversed.length + 4) =
      PMF.pure (finish ((Tape.moveLeft^[4 * reversed.length]) input)
        ((Tape.moveLeft^[reversed.length]) output)) := by
  induction reversed generalizing input output with
  | nil =>
      have hBlank : output.moveLeft.current = none := by
        simp [Tape.moveLeft, hLeft]
      simpa using stop input output hBlank
  | cons bit rest ih =>
      have hBit : output.moveLeft.current = some bit := by
        simp [Tape.moveLeft, hLeft]
      have hRest : output.moveLeft.left = rest.map some := by
        simp [Tape.moveLeft, hLeft]
      have hBudget : 7 * (bit :: rest).length + 4 =
          7 + (7 * rest.length + 4) := by simp; omega
      rw [hBudget, evalConfigWithin_add, cycle input output bit hBit,
        PMF.pure_bind]
      simp only [List.length_cons, Nat.mul_succ]
      rw [Function.iterate_add_apply, Function.iterate_succ_apply Tape.moveLeft rest.length]
      exact ih (moveLeftFour input) output.moveLeft hRest

private theorem runs_matching_left (input output : Tape) (reversed : List Bool)
    (hLeft : output.left = reversed.map some) :
    ∃ used, used ≤ 1 + (7 * reversed.length + 4) ∧
      RunsFor program (Configuration.ofTapes input output)
        (finish ((Tape.moveLeft^[4 * reversed.length]) input.moveLeft)
          ((Tape.moveLeft^[reversed.length]) output)) used := by
  have hEval : evalConfigWithin program (Configuration.ofTapes input output)
      (1 + (7 * reversed.length + 4)) =
      PMF.pure (finish ((Tape.moveLeft^[4 * reversed.length]) input.moveLeft)
        ((Tape.moveLeft^[reversed.length]) output)) := by
    rw [evalConfigWithin_add, enter, PMF.pure_bind]
    exact eval_matching_left input.moveLeft output reversed hLeft
  have hSupport : (finish ((Tape.moveLeft^[4 * reversed.length]) input.moveLeft)
      ((Tape.moveLeft^[reversed.length]) output)) ∈
      (evalConfigWithin program (Configuration.ofTapes input output)
        (1 + (7 * reversed.length + 4))).support := by
    rw [hEval]
    simp
  exact ((mem_support_evalConfigWithin_iff _ _ _ _).mp hSupport).toRunsFor_le

/-- On two equal-width marked response fields, the rewind restores the
first candidate and the original modulus to their initial heads. It
preserves the second comparison decision in the unconsumed input suffix. -/
theorem runs_matching_layout (width : Nat)
    (before : List (Option Bool))
    (first second modulus suffix tail : List Bool) (status : Bool)
    (hFirst : first.length = width) (hSecond : second.length = width)
    (hModulus : modulus.length = width) :
    let input : Tape :=
      { Tape.ofBits (status :: tail) with
        left := (DelimitedTapeComparison.marked second).reverse.map some ++
          (FiniteBitEncoding.delimit first).reverse.map some ++ some false :: before }
    let output : Tape :=
      { Tape.ofBits suffix with left := modulus.reverse.map some }
    ∃ target used,
      RunsFor program (Configuration.ofTapes input output) target used ∧
      target.halted = true ∧
      target.inputTape.Equivalent
        { Tape.ofBits (FiniteBitEncoding.delimit first ++
            DelimitedTapeComparison.marked second ++ status :: tail) with
          left := some false :: before } ∧
      target.outputTape.Equivalent (Tape.ofBits (modulus ++ suffix)) := by
  dsimp only
  let input : Tape :=
    { Tape.ofBits (status :: tail) with
      left := (DelimitedTapeComparison.marked second).reverse.map some ++
        (FiniteBitEncoding.delimit first).reverse.map some ++ some false :: before }
  let output : Tape :=
    { Tape.ofBits suffix with left := modulus.reverse.map some }
  obtain ⟨used, _, run⟩ := runs_matching_left input output modulus.reverse (by rfl)
  let target := finish ((Tape.moveLeft^[4 * modulus.reverse.length]) input.moveLeft)
    ((Tape.moveLeft^[modulus.reverse.length]) output)
  refine ⟨target, used, run, rfl, ?_, ?_⟩
  · let fieldPrefix := FiniteBitEncoding.delimit first ++
      DelimitedTapeComparison.marked second
    have hPrefixLength : fieldPrefix.length = 4 * width + 1 := by
      simp [fieldPrefix, marked_length, hFirst, hSecond]
      omega
    have hInput : input =
        { Tape.ofBits (status :: tail) with
          left := fieldPrefix.reverse.map some ++ some false :: before } := by
      simp [input, fieldPrefix, List.reverse_append, List.map_append,
        List.append_assoc]
    have hRewound : (Tape.moveLeft^[4 * modulus.reverse.length]) input.moveLeft =
        { Tape.ofBits (fieldPrefix ++ status :: tail) with
          left := some false :: before } := by
      have hWidth : modulus.reverse.length = width := by
        simpa using hModulus
      rw [hWidth]
      have hCount : 4 * width + 1 = fieldPrefix.length := hPrefixLength.symm
      change (Tape.moveLeft^[4 * width + 1]) input = _
      rw [hCount, hInput]
      exact Tape.iterate_moveLeft_ofBits_cons fieldPrefix status tail (some false :: before)
    change ((Tape.moveLeft^[4 * modulus.reverse.length]) input.moveLeft).Equivalent _
    rw [hRewound]
    exact Tape.Equivalent.refl _
  · have hOutput : ((Tape.moveLeft^[modulus.reverse.length]) output).Equivalent
        (Tape.ofBits (modulus ++ suffix)) := by
      simpa [output, hModulus, Tape.ofBits_empty_left] using
        Tape.iterate_moveLeft_ofBits modulus suffix []
    exact (Tape.moveLeft_moveRight_equivalent
      ((Tape.moveLeft^[modulus.reverse.length]) output)).trans hOutput

/-- The exact stopped state of the preceding range comparator is an
ordinary starting state for this finite rewind, without reloading tapes. -/
theorem runs_from_compared (width : Nat)
    (before : List (Option Bool))
    (first second modulus suffix tail : List Bool)
    (hFirst : first.length = width) (hSecond : second.length = width)
    (hModulus : modulus.length = width) :
    let beforeSecond :=
      (FiniteBitEncoding.delimit first).reverse.map some ++ some false :: before
    let compared := DelimitedTapeComparison.done
      (BinaryComparison.compare Ordering.eq (second.zip modulus))
      ((DelimitedTapeComparison.marked second).reverse.map some ++ beforeSecond)
      (modulus.reverse.map some) tail suffix
    ∃ target used,
      RunsFor program (Configuration.ofTapes compared.inputTape compared.outputTape) target used ∧
      target.halted = true ∧
      target.inputTape.Equivalent
        { Tape.ofBits (FiniteBitEncoding.delimit first ++
            DelimitedTapeComparison.marked second ++
              (BinaryComparison.compare Ordering.eq (second.zip modulus) == Ordering.lt)
                :: tail) with
          left := some false :: before } ∧
      target.outputTape.Equivalent (Tape.ofBits (modulus ++ suffix)) := by
  dsimp only
  let status :=
    BinaryComparison.compare Ordering.eq (second.zip modulus) == Ordering.lt
  simpa [DelimitedTapeComparison.done, Tape.write, Tape.ofBits, status,
    List.map_reverse, List.append_assoc] using
    runs_matching_layout width before first second modulus suffix tail
      status hFirst hSecond hModulus

end Machine.ChooseFirstFieldRewind
