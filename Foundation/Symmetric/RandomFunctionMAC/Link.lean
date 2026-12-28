module

public import Foundation.Oracle.Native.VerdictRestore
public import Foundation.Symmetric.RandomFunctionMAC.NativeOptimized

/-!
# Linking a random-function MAC caller to its verdict

The linked caller and verdict packet used by the execution and game proofs.
-/

@[expose] public section

namespace Foundation.Symmetric.RandomFunctionMACNativeOptimized.AnalysisLinked

open CryptoOracle.Interactive

def linkedCode (mask : List Bool) : Code := HaltReturn.host RandomFunctionMACNativeOptimized.code
  (NativeVerdictRestore.code mask)

theorem linkedCode_length (mask : List Bool) : (linkedCode mask).length =
    257 + 5 * mask.length := by
  rw [linkedCode, HaltReturn.host_length, RandomFunctionMACNativeOptimized.code_length,
    NativeVerdictRestore.code_length]
  omega

end Foundation.Symmetric.RandomFunctionMACNativeOptimized.AnalysisLinked
