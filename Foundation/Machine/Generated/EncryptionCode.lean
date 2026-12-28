module

public import Foundation.Machine.Generated.BlockEncryption
public import Foundation.Machine.StructuredCodeEncoding

/-!
# Instructions for fresh-key encryption

Computable instruction sequence of the proved fresh-key encryption.
Expose code independently of the noncomputable probability contracts so
resource constants and external execution can evaluate the same program.
-/

@[expose] public section

namespace Machine.GeneratedBlockEncryption

def fixedCode : Program :=
  (((((NativeFlaggedRequest.code.followedBy rewindBitstring).followedBy
        OneTimePad.keygen).followedBy
    eraseOutputBlock.swapTapes).followedBy rewindBitstring.swapTapes).followedBy
    FlaggedBlockXor.code.swapTapes).followedBy eraseOutputBlock

theorem fixedCode_eq : fixedCode = link.code := rfl

theorem fixedCode_length : fixedCode.length = 94 := by rw [fixedCode_eq]; exact code_length

theorem fixedCode_encoding_length :
    (StructuredCodeEncoding.program.encode fixedCode).length = 18331 := by
  rw [StructuredCodeEncoding.program_length]
  decide +kernel

end Machine.GeneratedBlockEncryption
