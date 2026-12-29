module

public import Foundation.Isogeny.CTIDH.Concrete
public import Foundation.Isogeny.CTIDH.Timing

/-!
# Public success law for the partitioned CSIDH degree list
-/

@[expose] public section

namespace CTIDH.Concrete
noncomputable section

open scoped ENNReal

variable {L : Layout} {P : CSIDH.Parameters} (π : Partition L P.degrees.length)

/-- Actual degree at one position of a batch. -/
def degree (i : Fin L.batches) (j : Fin (L.width i)) := P.degrees.get (π ⟨i, j⟩)

/-- Compute the public minimum without assuming the partition is sorted. -/
def least (i : Fin L.batches) :=
  Finset.univ.inf' ⟨⟨0, L.positive i⟩, Finset.mem_univ _⟩ (degree π i)

theorem least_gt_one (i : Fin L.batches) : 1 < least π i := by
  have h : 2 ≤ least π i := by
    apply Finset.le_inf'
    intro j _
    exact (P.valid _ (P.degrees.get_mem (π ⟨i, j⟩))).1.two_le
  exact h

theorem least_le (i : Fin L.batches) (j : Fin (L.width i)) :
    least π i ≤ degree π i j := Finset.inf'_le _ (Finset.mem_univ j)

/-- The exact success distribution depends only on the public minimum. -/
def clocks (i : Fin L.batches) : Timing.Clock :=
  letI : NeZero (least π i) := ⟨(least_gt_one π i).ne_zero⟩
  Timing.clock _ (least_gt_one π i)

/-- Artificial success for a selected prime in the actual partition. -/
def artificial (i : Fin L.batches) (j : Fin (L.width i)) : PMF Bool :=
  let p := least π i
  let l := degree π i j
  letI : NeZero (p * (l - 1)) :=
    ⟨mul_ne_zero (least_gt_one π i).ne_zero
      (Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (least_gt_one π i) (least_le π i j)))⟩
  Coin.threshold (l * (p - 1)) (p * (l - 1))

theorem slot_law (i : Fin L.batches) (j : Fin (L.width i)) (natural : PMF Bool)
    (law : natural true = ((degree π i j - 1 : ℕ) : ℝ≥0∞) / degree π i j) :
    Coin.both natural (artificial π i j) = (clocks π i).val := by
  let : NeZero (least π i) := ⟨(least_gt_one π i).ne_zero⟩
  let : NeZero (least π i * (degree π i j - 1)) :=
    ⟨mul_ne_zero (least_gt_one π i).ne_zero
      (Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (least_gt_one π i) (least_le π i j)))⟩
  exact Coin.equalized (least_gt_one π i) (least_le π i j) natural law

/-- Specialization with no externally supplied complete-plan distribution. -/
def scheduled (T : CSIDH.Correspondence P) : Instance :=
  instanceOf T π (Timing.sessions L (clocks π) L.defaultPicks)

end
end CTIDH.Concrete
