module

public import Foundation.Crypto.Logic.Polygraph.ResearchGuardWidth
meta import Foundation.Crypto.Logic.Polygraph.ResearchGuardWidth

/-!
# Testing both sides of the exact width thresholds
-/

@[expose] public section

namespace Foundation.Examples.ResearchGuardWidth
open CryptoLogic.Polygraph.MixedCircuit
open CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel

/-- Inspect the generated cell itself, including the support of detours. -/
def testWheel (m k : Nat) (allowed : Finset Unit) : Option (Nat × Nat) :=
  match solve m k allowed with
  | .found c _ _ => some (width c, (PresentedCell.support c).card)
  | .impossible _ => none

/--
info: [(4, some (2, 0), none, some (2, 0), none), (6, some (3, 0), none, some (2, 1), none),
  (12, some (6, 0), none, some (2, 1), none), (200, some (100, 0), none, some (2, 1), none)]
-/
#guard_msgs (whitespace := lax) in
#eval [0,1,4,98].map fun m =>
  (2*(m+2), testWheel m (m+2) ∅, testWheel m (m+1) ∅, testWheel m 2 {()}, testWheel m 1 {()})

end Foundation.Examples.ResearchGuardWidth
