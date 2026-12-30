module

public import Foundation.Isogeny.ThetaCGL.Exact
public import Foundation.Isogeny.ThetaCGL.QuarticExample
public import Foundation.Isogeny.ThetaCGL.Splitting

/-!
# Theta-CGL in dimension one with radical two- and four-isogenies

`ThetaCGL.Parameters.quotient` proves the Legendre transition.
`ThetaCGL.probability` and `ThetaCGL.standard_bound` give the two graph
reductions. `ThetaCGL.Quartic.Parameters.refinement` connects Algorithm 5 to two
steps of Algorithm 1. `ThetaCGL.Example` verifies both in characteristic seven.
`ThetaCGL.Exact.secure` and `ThetaCGL.Quartic.Exact.secure` use exactly one
binary edge per message bit, without any terminal padding.
`ThetaCGL.Splitting.radical` derives existence of all required radicals
from rational splitting of the quotients. `ThetaCGL.Exact.standard_secure`
uses the ordinary CGL graph assumption for p ≡ 1 mod 12.
-/
