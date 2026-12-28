module

public import Foundation.Crypto.Semantics.Probability.ClassicalBitEightBitNeighborRows.Row20

/-!
# Neighbor certificate for row 21
-/

public section

namespace Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.EightBitTable

set_option maxRecDepth 65536 in
-- A row splits into 33 kernel checks. The first rows require the most reductions.
set_option maxHeartbeats 1600000 in
set_option Elab.async false in
theorem neighborRow_21_checked : neighborRowCheck 21 := by
  unfold neighborRowCheck
  intro b
  fin_cases b <;> decide +kernel

end Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.EightBitTable
