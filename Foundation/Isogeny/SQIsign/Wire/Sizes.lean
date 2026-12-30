module

public import Foundation.Isogeny.SQIsign.Wire.Signature

/-!
# Encoded sizes from Table 11

The constants below are checked against the actual parameters, including
rounding each response entry to its own byte boundary.
-/

@[expose] public section

namespace SQIsign.Wire

/-- One row per level, in field, response entry, challenge, public key,
signature order. -/
def widths (P : Parameters) :=
  (fieldBytes P.p, octets (P.exponent + 2), octets P.bits, publicKeyBytes P, signatureBytes P)

theorem sizes : widths levelI = (41, 25, 16, 83, 200) ∧
    widths levelIII = (64, 38, 24, 129, 306) ∧
    widths levelV = (84, 51, 32, 169, 406) := by decide +kernel

theorem levelI_length (σ : Signature levelI) : (encode levelI σ).length = 200 :=
  (length _ _).trans (congrArg (fun z => z.2.2.2.2) sizes.1)

theorem levelIII_length (σ : Signature levelIII) : (encode levelIII σ).length = 306 :=
  (length _ _).trans (congrArg (fun z => z.2.2.2.2) sizes.2.1)

theorem levelV_length (σ : Signature levelV) : (encode levelV σ).length = 406 :=
  (length _ _).trans (congrArg (fun z => z.2.2.2.2) sizes.2.2)

end SQIsign.Wire
