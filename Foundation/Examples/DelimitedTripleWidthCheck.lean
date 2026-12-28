module

public import Foundation.Machine.Delimited.TripleWidthCheck

/-!
# A three-column counter for a delimited field
-/

public section

namespace Foundation.Examples.DelimitedTripleWidthCheck

open Machine.FiniteBitEncoding

-- Check the empty field, a dangling marker, a wrong width and an untouched suffix.
example : matchesWidth [false] 0 = true := by decide
example : matchesWidth [true] 0 = false := by decide
example : matchesWidth [true, true, false] 0 = false := by decide
example : matchesWidth [true, true, false, true] 1 = true := by decide

example (raw : List Bool) (width : Nat) (h : matchesWidth raw width = true) :
    ∃ field tail, delimit field ++ tail = raw ∧ field.length = width :=
  matchesWidth_eq_true.mp h

/-- Three concatenated two-bit instance fields act as a six-cell counter
for one two-bit delimited element. The actual bits may be mixed. -/
example :
    Machine.RunsFor Machine.DelimitedTripleWidthCheck.program
      (Machine.DelimitedTripleWidthCheck.start [] []
        ([true, false] ++ [false, true] ++ [true, true]) [false, true] [])
      (Machine.DelimitedTripleWidthCheck.finish [] []
        ([true, false] ++ [false, true] ++ [true, true]) [false, true] [])
      23 := by
  apply Machine.DelimitedTripleWidthCheck.runs_matching_length
  decide

example :
    (Machine.evalConfigWithin Machine.DelimitedTripleWidthCheck.program
      (Machine.DelimitedTripleWidthCheck.start [] []
        ([true, false] ++ [false, true] ++ [true, true]) [false, true] [])
      (9 * (2 + 2 + 1) + 6)).map
        (fun c => c.outputTape.current) = PMF.pure (some true) := by
  apply Machine.DelimitedTripleWidthCheck.eval_width_status
  decide

example :
    (Machine.evalConfigWithin Machine.DelimitedTripleWidthCheck.program
      (Machine.DelimitedTripleWidthCheck.start [] []
        ([true, false] ++ [false, true] ++ [true, true]) [false] [])
      (9 * (2 + 1 + 1) + 6)).map
        (fun c => c.outputTape.current) = PMF.pure (some false) := by
  apply Machine.DelimitedTripleWidthCheck.eval_width_status
  decide

example (input output : Machine.Tape) :
    ∃ target used, used ≤ 9 * (input.right.length + 1) + 6 ∧
      Machine.RunsFor Machine.DelimitedTripleWidthCheck.program
        { inputTape := input, outputTape := output } target used ∧
      target.halted = true :=
  Machine.DelimitedTripleWidthCheck.terminates_from_anyTape input output

end Foundation.Examples.DelimitedTripleWidthCheck
