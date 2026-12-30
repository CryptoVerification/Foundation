module

public import Foundation.Examples.RandomFunctionMACWiringCoherence
public import Foundation.Logic.Polygraph.ResearchWiringCost
meta import Foundation.Examples.RandomFunctionMACWiringCoherence
meta import Foundation.Logic.Polygraph.ResearchWiringCost

/-!
# Two comparison strategies on the same MAC wiring paths

The equality of the joint game uses the endpoint theorem for a compiled
wiring path. It is independent of the choice of higher comparison.
-/

@[expose] public section

namespace Foundation.Symmetric.RandomFunctionMACWiringCoherence
open Foundation.Logic.Polygraph.FiniteWiring.Higher
open Research
open RandomFunctionMACFiniteWiring (certificate inverseCertificate)

def viaNormalization : Four leftThenRight rightThenLeft := coherent _ _

theorem comparison_profile :
    beforeGame = afterGame ∧
    charge viaNormalization = 2 * (localCost certificate + localCost inverseCertificate) + 28 ∧
    charge independentOrders = 6 :=
  ⟨live_left_then_right, interchange_profile certificate inverseCertificate⟩

/-- info: (124, 43, 235, 74, 646, 6) -/
#guard_msgs in
#eval (nodes certificate, nodes inverseCertificate, localCost certificate,
  localCost inverseCertificate, charge viaNormalization, charge independentOrders)

end Foundation.Symmetric.RandomFunctionMACWiringCoherence
