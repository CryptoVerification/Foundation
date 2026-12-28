module

public import Foundation.Crypto.Semantics.Probability.ClassicalBitEightBitNeighborRows.Row12

/-!
# Neighbor certificate for row 13
-/

public section

namespace Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.EightBitTable

set_option maxRecDepth 65536 in
-- A row splits into 33 kernel checks. The first rows require the most reductions.
set_option maxHeartbeats 1600000 in
set_option Elab.async false in
theorem neighborRow_13_checked : neighborRowCheck 13 := by
  unfold neighborRowCheck
  intro b
  fin_cases b <;> decide +kernel

end Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.EightBitTable
