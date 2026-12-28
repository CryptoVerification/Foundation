module

public import Mathlib.Logic.Encodable.Basic

/-!
# Typed code and compilers

Machine indices, typed code and composition of compiler primitives.
-/

@[expose] public section

namespace Crypto

/-- A collection of code types and registered, typed compiler primitives.
The evaluator receives only finite syntax and source code. -/
structure CodeSystem where
  /-- A machine index fixes the type of programs it accepts. -/
  Machine : Type
  /-- Programs that run on a machine with the given index. -/
  Code : Machine → Type
  /-- An encoding of machine indices by natural numbers. -/
  machineEncodable : Encodable Machine
  /-- Primitive compiler instructions indexed by their source and target machines. -/
  Primitive : Machine → Machine → Type
  /-- An encoding of the programs at each machine. -/
  codeEncodable : ∀ m, Encodable (Code m)
  /-- An encoding of the instructions for each pair of machines. -/
  primitiveEncodable : ∀ m n, Encodable (Primitive m n)
  /-- Execute one compiler instruction on a source program. -/
  runPrimitive : ∀ {m n}, Primitive m n → Code m → Code n

/-- A typed sequence of compiler primitives between two machine indices. -/
inductive Compiler (K : CodeSystem) : K.Machine → K.Machine → Type where
  /-- Leave the program on machine `m` unchanged. -/
  | identity (m) : Compiler K m m
  /-- Apply one instruction to the input program. -/
  | primitive {m n} : K.Primitive m n → Compiler K m n
  /-- Run the first compiler and pass its output to the second. -/
  | comp {m n k} : Compiler K m n → Compiler K n k → Compiler K m k

namespace Compiler

variable {K : CodeSystem}

/-- Apply the compiler to source code, obtaining code for the target machine. -/
def run {m n} : Compiler K m n → K.Code m → K.Code n
  | .identity _, code => code
  | .primitive p, code => K.runPrimitive p code
  | .comp first second, code => second.run (first.run code)

@[simp] theorem run_identity (m) (code : K.Code m) : (identity m).run code = code := rfl
@[simp] theorem run_comp {m n k} (first : Compiler K m n) (second : Compiler K n k)
    (code : K.Code m) : (first.comp second).run code = second.run (first.run code) := rfl

theorem comp_assoc_run {m n k l} (first : Compiler K m n) (second : Compiler K n k)
    (third : Compiler K k l) (code : K.Code m) :
    ((first.comp second).comp third).run code = (first.comp (second.comp third)).run code := rfl

end Compiler

end Crypto
