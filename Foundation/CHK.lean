module

public import Foundation.CHK.Family
public import Foundation.Crypto.Semantics.Security.INDCCA2
public import Foundation.Notions.PKE.INDCCA2.Channel

/-!
# Chosen-ciphertext security from IBE and strong one-time signatures

Use `CHK.scheme` for the construction, `CHK.correct` for correctness and `CHK.advantage_le`
for the two-reduction bound. The family theorems are `CHK.boundedOn` and `CHK.secure`.
-/
