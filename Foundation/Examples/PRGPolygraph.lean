module

public import Foundation.Crypto.Diagram.Translation
public import Foundation.Examples.PRGEncryption
public import Foundation.Symmetric.PRG.Polygraph

meta import Foundation.Crypto.Diagram.Translation
meta import Foundation.Examples.PRGEncryption
meta import Foundation.Symmetric.PRG.Polygraph

/-!
# Executing the PRG diagram by local rules

Execute the local-rule PRG diagram without interpreting security, then
connect the same emitted programs to the existing finite masking machine.
-/

@[expose] public section

namespace Foundation.Symmetric.PolygraphExamples

open Machine CryptoLogic.General CryptoLogic.General.Backends
open Generator

def programs (output : List (Nat × Sigma system.Code)) : List (Nat × Masking.Code) :=
  output.filterMap fun (i, code) => match code with
    | ⟨.masking, program⟩ => some (i, program)
    | _ => none

/-- info: true -/
#guard_msgs in
#eval programs (Crypto.Diagram.run Polygraph.proof Examples.testProgram) ==
  [(0, .masked false Examples.testProgram), (0, .masked true Examples.testProgram)]

/-- info: [0, 0] -/
#guard_msgs in
#eval Polygraph.proof.occurrences.map Fin.val

/-- info: [(some false, 43), (some true, 43)] -/
#guard_msgs in
#eval (programs (Crypto.Diagram.run Polygraph.proof Examples.testProgram)).map
  fun (_, code) =>
    let (finish, used) := Masking.simulate code false
      (Examples.testGenerator.reductionTime (fun _ => 14) 0)
      (Masking.initial code Examples.testHeader [false, false] [true, false] [false, true])
    (Masking.result finish, used)

/-- info: [(none, 42), (none, 42)] -/
#guard_msgs in
#eval (programs (Crypto.Diagram.run Polygraph.proof Examples.testProgram)).map
  fun (_, code) =>
    let (finish, used) := Masking.simulate code false
      (Examples.testGenerator.reductionTime (fun _ => 14) 0 - 1)
      (Masking.initial code Examples.testHeader [false, false] [true, false] [false, true])
    (Masking.result finish, used)

-- Direct code interpretation agrees with reconstruction on this local proof.
example : Polygraph.proof.eval
    (Crypto.codeModel Polygraph.parameters Polygraph.context.length)
    (fun i code => [(i, ⟨Polygraph.language.machine (Polygraph.context.claim i).object, code⟩)]) 0 =
    (Crypto.Diagram.plan Polygraph.proof).run :=
  Crypto.Diagram.code_eval Polygraph.proof

end Foundation.Symmetric.PolygraphExamples
