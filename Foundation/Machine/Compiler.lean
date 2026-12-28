module

public import Foundation.Machine.Choose.ChallengeCompletion
public import Foundation.Machine.Guarded.Result
public import Foundation.Machine.Subroutine

import all Mathlib.Tactic.DeriveEncodable

/-!
# Compilation of machine programs
-/

@[expose] public section

open scoped Machine.Encoding

namespace Machine

/-- A small finite syntax of program-code constructions. Every constructor
has a structurally recursive executable interpreter. Semantic correctness
of a particular construction remains a separate proof obligation. -/
inductive ProgramCompiler where
  | identity
  | constant (code : Program)
  | prefix (code : Program)
  | suffix (code : Program)
  | twoCalls (pre middle post : Program)
  | guarded
  | chooseChallenge (normalizer multiply : Program)
  | comp (first second : ProgramCompiler)
  deriving Repr

derive_encodable ProgramCompiler

namespace ProgramCompiler

def run : ProgramCompiler → Program → Program
  | .identity, source => source
  | .constant code, _ => code
  | .prefix code, source => code ++ source
  | .suffix code, source => source ++ code
  | .twoCalls pre middle post, source =>
      Program.withTwoSubroutines pre middle post source
  | .guarded, source => GuardedCompiler.rawCompile source
  | .chooseChallenge normalizer multiply, source =>
      GuardedCompiler.chooseChallengeGuessCompile source normalizer multiply source
  | .comp first second, source => second.run (first.run source)

/-- This constructor emits two rebased source blocks. It supplies finite
code construction, while protocol correctness and runtime remain separate
proof obligations. -/
@[simp] theorem run_twoCalls (pre middle post source : Program) :
    (twoCalls pre middle post).run source =
      Program.withTwoSubroutines pre middle post source := rfl

/-- A finite compiler constructor for the proved guarded simulation,
including charged preparation and raw-output extraction. -/
@[simp] theorem run_guarded (source : Program) :
    guarded.run source = GuardedCompiler.rawCompile source := rfl

/-- Finite syntax for the complete choose/challenge/guess construction.
Only the two fixed operation codes and the source code determine the result;
the constructor itself asserts no runtime or semantic certificate. -/
@[simp] theorem run_chooseChallenge (normalizer multiply source : Program) :
    (chooseChallenge normalizer multiply).run source =
      GuardedCompiler.chooseChallengeGuessCompile source normalizer multiply source := rfl

/-- A finite bitstring-to-bitstring compiler. Invalid source codes are
rejected; valid source codes yield the encoding of the transformed program. -/
def runCode (C : ProgramCompiler) (bits : List Bool) : Option (List Bool) :=
  (Program.decode bits).map (fun p => Program.encode (C.run p))

@[simp] theorem runCode_encode (C : ProgramCompiler) (p : Program) :
    C.runCode (Program.encode p) = some (Program.encode (C.run p)) := by
  simp [runCode]

end ProgramCompiler

end Machine
