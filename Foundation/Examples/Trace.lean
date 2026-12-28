module

import Foundation.Crypto.Proof
import Mathlib.Logic.Equiv.List

meta import Foundation.Crypto.Proof
meta import Mathlib.Logic.Equiv.List

/-!
# Follow the two branches of a proof

Run `lake env lean Foundation/Examples/Trace.lean` to see both output lists.
Here a program records the labels it visits. No security model is involved.
-/

namespace Foundation.Examples.Trace

open Crypto

/-- A compiler appends one label to an input program. -/
abbrev traces : CodeSystem where
  Machine := Unit
  Code := fun _ => List Nat
  machineEncodable := inferInstance
  Primitive := fun _ _ => Nat
  codeEncodable := fun _ => inferInstance
  primitiveEncodable := fun _ _ => inferInstance
  runPrimitive := fun label path => path ++ [label]

inductive Goal where
  | target | premise

inductive Unary : Goal → Goal → Type where
  | record (label : Nat) : Unary .premise .premise

inductive Binary : Goal → Goal → Goal → Type where
  | split : Binary .target .premise .premise

/-- Rules label the two branches and record each passage through a compiler. -/
abbrev rules : Language traces where
  Object := Goal
  machine := fun _ => ()
  Unary := Unary
  unaryCompiler := fun rule => match rule with
    | .record label => .primitive label
  Binary := Binary
  binaryCompilers := fun rule => match rule with
    | .split => (.primitive 1, .primitive 2)

/-- The assumption used by both branches, with trivial public parameters. -/
abbrev premise : Claim (.unit rules) := ⟨.premise, ()⟩

/-- Apply a binary rule, then a unary rule on the left branch. -/
def proof : Proof (.copies 2 premise) .target () :=
  .binary Binary.split (.step (Unary.record 3) (.hyp 0)) (.hyp 1)

/-- Each position is paired with the program delivered to that assumption. -/
def outputs {Γ : Context (.unit rules)} (d : Proof Γ .target ()) : List (Nat × List Nat) :=
  (d.run []).map fun output => (output.1, output.2.2)

#eval outputs proof
#eval outputs proof.contract

example : outputs proof = [(0, [1, 3]), (1, [2])] := rfl
example : outputs proof.contract = [(0, [1, 3]), (0, [2])] := rfl

end Foundation.Examples.Trace
