module

public import Foundation.Isogeny.SQIsign.Basis

/-!
# Recovering the product kernel from the transmitted matrix

The auxiliary basis change is inverted on the source points. The second
matrix describes the corresponding change on the challenge. After compression,
only the two reconstructed bases and that second matrix are available.
-/

@[expose] public section

namespace SQIsign.Kani

variable {C A B T : Type} [AddCommGroup C] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] {q d e : Nat}

/-- A predicate on a pair of bases stating exactly what kernel they generate. -/
def Presents (f : C × B →+ A × T) (X : C × C) (Y : B × B) :=
  ∀ z, f z = 0 ↔ ∃ i j : ℤ,
    z = i • ((4 : Nat) • (X.1, Y.1)) + j • ((4 : Nat) • (X.2, Y.2))

/-- The invariant of the two changes of basis in Algorithm 3.9. -/
structure Packing (K : Diamond C A B T q d) (e : Nat) (X : C × C) (Y : B × B)
    (m : Matrix (e + 2)) where
  /-- Starting commitment basis. -/
  points : A × A
  /-- The order and generation properties on the geometric torsion. -/
  full : Full e points
  /-- Precision of the challenge basis reconstructed from its hint. -/
  bounded : Bounded (e + 2) X
  /-- Coordinate transformation from the auxiliary basis. -/
  change : Matrix (e + 2)
  /-- The inverse applied to the response basis. -/
  undo : Matrix (e + 2)
  /-- Local inverse law on the starting points. -/
  inverse : act (act points undo) change = points
  /-- The auxiliary hint reconstructs the basis in the common coordinates. -/
  auxiliary : act (along K.ψ.map points) undo = Y
  /-- Output matrix equation, before normalization. -/
  challenge : act X m = act (along K.φ.dual points) undo

namespace Packing

variable {K : Diamond C A B T q d} {X : C × C} {Y : B × B} {m : Matrix (e + 2)}
    (P : Packing K e X Y m)

include P in
theorem presents (sum : q + d = 2 ^ e) (odd : Odd q) : Presents K.verify (act X m) Y := by
  rw [← P.auxiliary, P.challenge, ← natural, ← natural]
  have h := (P.full.change P.undo P.change P.inverse).spans
  exact K.generators sum odd h

include P in
/-- The verifier may read the same signed basis or its simultaneous negative. -/
theorem normalized (sum : q + d = 2 ^ e) (odd : Odd q) :
    Presents K.verify (act X (normalize m)) Y ∨ Presents K.verify (-act X (normalize m)) Y := by
  rcases normalize_act X m P.bounded with h | h
  · exact .inl (h.symm ▸ P.presents sum odd)
  · rw [h, neg_neg]
    exact .inr (P.presents sum odd)

end Packing
end SQIsign.Kani
