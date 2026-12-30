module

public import Foundation.Isogeny.SIKE.Public.Iteration
public import Foundation.Isogeny.SIKE.Public.P434

/-!
# Exact public torsion certificates for SIKEp434
-/

@[expose] public section

open Isogeny

namespace SIKE.Public.P434

open Isogeny.Modulus

set_option maxRecDepth 50000 in
theorem binary : XZ.check p 2 (p434.two - 1) two = true := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem ternary : XZ.check p 3 (p434.three - 1) three = true := by
  decide +kernel

/-- The first published pair as a basis in the public two-power torsion. -/
def leftBasis : SIDH.Basis (Points (K p)) (2 ^ p434.two) :=
  basis left (Or.inl rfl) binary

/-- The second published pair as a basis in the public three-power torsion. -/
def rightBasis : SIDH.Basis (Points (K p)) (3 ^ p434.three) :=
  basis right (Or.inr rfl) ternary

end SIKE.Public.P434
