import Mathlib.Logic.Encodable.Basic

/-! Machine indices, typed code and composition of compiler primitives. -/
namespace Crypto

/-- A collection of code types and registered, typed compiler primitives.
The evaluator receives only finite syntax and source code. -/
structure CodeSystem where
  Machine : Type
  Code : Machine → Type
  machineEncodable : Encodable Machine
  Primitive : Machine → Machine → Type
  codeEncodable : ∀ m, Encodable (Code m)
  primitiveEncodable : ∀ m n, Encodable (Primitive m n)
  runPrimitive : ∀ {m n}, Primitive m n → Code m → Code n

inductive Compiler (K : CodeSystem) : K.Machine → K.Machine → Type where
  | identity (m) : Compiler K m m
  | primitive {m n} : K.Primitive m n → Compiler K m n
  | comp {m n k} : Compiler K m n → Compiler K n k → Compiler K m k

namespace Compiler

variable {K : CodeSystem}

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
