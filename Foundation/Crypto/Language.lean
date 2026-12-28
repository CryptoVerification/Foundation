import Foundation.Crypto.Code

/-! A language of typed rules. Their compilers depend only on syntax. -/
namespace Crypto

universe a b

-- Object types and rule labels can inhabit different universes.
set_option linter.checkUnivs false in
/-- Only names, machine indices, and pure compiler syntax live here. -/
structure Language (K : CodeSystem) where
  Object : Type a
  machine : Object → K.Machine
  Unary : Object → Object → Type b
  unaryCompiler : ∀ {X Y}, Unary X Y → Compiler K (machine X) (machine Y)
  Binary : Object → Object → Object → Type b
  binaryCompilers : ∀ {X Y Z}, Binary X Y Z →
    Compiler K (machine X) (machine Y) × Compiler K (machine X) (machine Z)

inductive Route {K : CodeSystem} (L : Language.{a, b} K) : L.Object → L.Object → Type (max a b) where
  | identity (X) : Route L X X
  | primitive {X Y} : L.Unary X Y → Route L X Y
  | seq {X Y Z} : Route L X Y → Route L Y Z → Route L X Z

namespace Route

variable {K : CodeSystem} {L : Language.{a, b} K}

def compiler {X Y} : Route L X Y → Compiler K (L.machine X) (L.machine Y)
  | .identity X => .identity (L.machine X)
  | .primitive e => L.unaryCompiler e
  | .seq first second => .comp first.compiler second.compiler

end Route

end Crypto
