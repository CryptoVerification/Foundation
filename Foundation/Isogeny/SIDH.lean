module

public import Foundation.Isogeny.SIDH.Packet

/-!
# Functional correctness of the historical SIDH protocol

Sections 1.3.6 and 1.3.7 of the SIKE specification, uncompressed triples.
The specification warns against use of SIDH or SIKE. This module makes
no cryptographic security claim.
-/

@[expose] public section

namespace SIDH

open Geometry
noncomputable section

/-- One endpoint uses a prime-power basis on the agreed starting curve. -/
structure Side {D : Geometry} (E : D.Curve) where
  /-- Isogeny degree at each layer. -/
  prime : Nat
  /-- Number of layers. -/
  exponent : Nat
  /-- Each elementary degree is prime. -/
  valid : prime.Prime
  /-- All three opposite public points avoid two-torsion. -/
  large : 2 < prime ^ exponent
  /-- Starting public basis. -/
  basis : Basis (D.Point E) (prime ^ exponent)

namespace Side

variable {D : Geometry} {F : Type} [Field F] {E : D.Curve}
  (A C : Side E) (B : D.Backend) (M : Model D F)

/-- Starting kernel and all of its successive quotient maps. -/
def path (s : Nat) := B.chain A.prime A.exponent (A.basis.point s)

theorem quotient (s : Nat) : Quotient (A.path B s) (A.basis.point s) :=
  B.quotient A.valid A.exponent _ (A.basis.order s)

/-- Transport the other basis and publish exactly three abscissas. -/
def isogen (s : Nat) : Triple F :=
  let f := A.path B s
  M.pack ⟨f.target, f.push C.basis.p, f.push C.basis.q⟩

/-- Recover a compatible pair and form the second-stage quotient. -/
def isoex (s : Nat) (pk : Triple F) : Option D.Value :=
  (M.decode pk).map fun r =>
    D.j (B.chain A.prime A.exponent (r.p + s • r.q)).target

/-- Both parties accept, and their j-invariants coincide. -/
theorem agree (co : Nat.Coprime (A.prime ^ A.exponent) (C.prime ^ C.exponent))
    (s t : Nat) :
    ∃ j, A.isoex B M s (C.isogen A B M t) = some j ∧
      C.isoex B M t (A.isogen C B M s) = some j := by
  have a := A.quotient B s
  have c := C.quotient B t
  obtain ⟨p, q, e, h⟩ := M.read (f := C.path B t) c.kernel A.basis A.large
    (by rw [C.basis.order]; exact co) s
  obtain ⟨u, v, e', h'⟩ := M.read (f := A.path B s) a.kernel C.basis C.large
    (by rw [A.basis.order]; exact co.symm) t
  have same := B.exchange A.valid C.valid co a c (A.basis.order s) (C.basis.order t) h' h
  unfold isoex isogen
  dsimp only
  rw [e, e', Option.map_some, Option.map_some, same]
  exact ⟨_, rfl, rfl⟩

end Side
end
end SIDH
