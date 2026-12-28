module

public import Foundation.Machine.Binary.Encoding

/-!
# Input to a framed scalar sampler

The samplers that save and discard the request consume the same bitstring. The order occupies
the middle field, between the encoded modulus and the generator.
-/

@[expose] public section

namespace Machine

/-- Frame the group data with the security parameter and a fixed-width order field. -/
def scalarRequest (n : Nat) (modulus generator : List Bool) (q : Nat) : List Bool :=
  encodeSecurityParameter n ++ frame (modulus ++ Binary.encode (n + 3) q ++ generator)

end Machine
