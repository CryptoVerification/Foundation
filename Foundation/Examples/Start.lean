module

import Foundation

/-!
# Combining two hypotheses

Use the default import to construct a proof, recover its diagram and check its program order.
The model only enters the soundness argument.
-/

namespace Foundation.Examples.Start

open Crypto

variable {K : CodeSystem} {L : Language K} {X Y Z : L.Object}

/-- The two assumptions are ordered. -/
abbrev inputs (L : Language K) (Y Z : L.Object) : Context (.unit L) :=
  .two ⟨Y, ()⟩ ⟨Z, ()⟩

/-- Use the first assumption on the left and the second on the right. -/
def combine (r : L.Binary X Y Z) : Proof (inputs L Y Z) X () :=
  .binary r (.hyp 0) (.hyp 1)

example (r : L.Binary X Y Z) (p : K.Code (L.machine X)) :
    ((combine (L := L) r).run p).map Prod.fst = [0, 1] := rfl

/-- Diagrams expose wiring, and recover the same derivation and program order. -/
example (r : L.Binary X Y Z) (p : K.Code (L.machine X)) :
    let d : Diagram (inputs L Y Z) X () := .binary r (.hyp 0) (.hyp 1)
    d.toProof = combine (L := L) r ∧ d.run p = (combine (L := L) r).run p := by
  simp [Diagram.run, combine]

example (r : L.Unary X Y) (s : L.Unary Y Z) :
    let d : Diagram (inputs L Y Z) X () := .step r (.unary (.primitive s) (.hyp 1))
    d.toProof = .step r (.unary (.primitive s) (.hyp 1)) := by
  simp

/-- Only the security argument requires a model. -/
example {S : Signature L} (M : Model (.unit L) S) (r : L.Binary X Y Z)
    (left : (S.interpret Y).Secure (M.family (X := Y) ()))
    (right : (S.interpret Z).Secure (M.family (X := Z) ())) :
    (S.interpret X).Secure (M.family (X := X) ()) :=
  M.sound₂ (combine (L := L) r) left right

/-- Two uses of a single hypothesis still request two programs. -/
abbrev single (L : Language K) (Y : L.Object) : Context (.unit L) := .one ⟨Y, ()⟩

/-- Supply the same assumption to both branches of a binary rule. -/
def twice (r : L.Binary X Y Y) : Proof (single L Y) X () :=
  .binary r (.hyp 0) (.hyp 0)

example (r : L.Binary X Y Y) (p : K.Code (L.machine X)) :
    ((twice (L := L) r).run p).map Prod.fst = [0, 0] := rfl

example (r : L.Binary X Y Y) (p : K.Code (L.machine X)) :
    let d : Proof (Context.copies (P := .unit L) 2 ⟨Y, ()⟩) X () := .binary r (.hyp 0) (.hyp 1)
    d.contract.run p = (d.run p).map (fun x => (0, x.2)) :=
  Proof.run_contract _ _

example (r : L.Unary X Y) (s : L.Unary Y Z) : Proof (single L Z) X () :=
  .step r (.step s (.hyp 0))

example (r : L.Unary X Y) (s : L.Unary Y Z) : Proof (single L Z) X () :=
  .unary (.seq (.primitive r) (.primitive s)) (.hyp 0)

-- Even if both premises have the same type, position 2 is out of bounds.
example (r : L.Binary X Y Y) : Proof (inputs L Y Y) X () := by
  fail_if_success exact .binary r (.hyp 0) (.hyp 2)
  exact .binary r (.hyp 0) (.hyp 1)

example (r : L.Binary X Y Y) : Diagram (inputs L Y Y) X () := by
  fail_if_success exact .binary r (.hyp 2) (.hyp 1)
  exact .binary r (.hyp 0) (.hyp 1)

-- A different judgment at a valid position is also rejected.
example (r : L.Binary X Y Z) : Proof (inputs L Y Z) X () := by
  fail_if_success exact .binary r (.hyp 1) (.hyp 0)
  exact .binary r (.hyp 0) (.hyp 1)

end Foundation.Examples.Start
