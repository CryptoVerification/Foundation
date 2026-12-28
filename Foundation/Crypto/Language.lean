module

public import Foundation.Crypto.Code

/-!
# Syntax of typed cryptographic rules

A language of typed rules. Their compilers depend only on syntax.
-/

@[expose] public section

namespace Crypto

universe a b

-- Object types and rule labels can inhabit different universes.
set_option linter.checkUnivs false in
/-- Only names, machine indices, and pure compiler syntax live here. -/
structure Language (K : CodeSystem) where
  /-- Names of the goals in this language. -/
  Object : Type a
  /-- The machine on which code for a goal runs. -/
  machine : Object → K.Machine
  /-- A primitive reduction from a conclusion to a single premise. -/
  Unary : Object → Object → Type b
  /-- Compile code for the conclusion into code for the premise. -/
  unaryCompiler : ∀ {X Y}, Unary X Y → Compiler K (machine X) (machine Y)
  /-- A rule with one conclusion followed by its left and right premises. -/
  Binary : Object → Object → Object → Type b
  /-- The two compilers in premise order. Both receive the conclusion code. -/
  binaryCompilers : ∀ {X Y Z}, Binary X Y Z →
    Compiler K (machine X) (machine Y) × Compiler K (machine X) (machine Z)

/-- A typed path of unary rules, including the empty path at any object. -/
inductive Route {K : CodeSystem} (L : Language.{a, b} K) : L.Object →
    L.Object → Type (max a b) where
  /-- Stay at the same goal without applying a rule. -/
  | identity (X) : Route L X X
  /-- Follow one unary rule from its conclusion to its premise. -/
  | primitive {X Y} : L.Unary X Y → Route L X Y
  /-- Continue the first route from its endpoint along the second. -/
  | seq {X Y Z} : Route L X Y → Route L Y Z → Route L X Z

namespace Route

variable {K : CodeSystem} {L : Language.{a, b} K}

/-- Compose the compilers along the route, preserving its source and target machines. -/
def compiler {X Y} : Route L X Y → Compiler K (L.machine X) (L.machine Y)
  | .identity X => .identity (L.machine X)
  | .primitive e => L.unaryCompiler e
  | .seq first second => .comp first.compiler second.compiler

end Route

end Crypto
