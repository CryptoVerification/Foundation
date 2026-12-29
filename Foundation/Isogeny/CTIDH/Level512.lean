module

public import Foundation.Isogeny.CTIDH.Count
public import Foundation.Isogeny.CTIDH.Public
public import Mathlib.Data.Fin.VecNotation

/-!
# Eleven-batch CTIDH on the CSIDH-512 characteristic

Widths and one-norm bounds are the B = 11 row of Table 1. These checks
count private vectors, without asserting distinctness of public curves.
-/

@[expose] public section

namespace CTIDH.Level512

open CSIDH.Level512

/-- Eleven consecutive batches of the original 74 primes. -/
def layout : Layout where
  batches := 11
  width := ![3, 5, 6, 7, 7, 8, 7, 9, 10, 11, 1]
  positive := by decide +kernel
  radius := ![11, 18, 19, 20, 20, 21, 20, 21, 21, 21, 1]

theorem slots : ∑ i, layout.width i = params.degrees.length := by decide +kernel

theorem successes : ∑ i, layout.radius i = 193 := by decide +kernel

/-- Use ascending prime order with the batch boundaries from the table. -/
def partition : Partition layout params.degrees.length :=
  finSigmaFinEquiv.trans (finCongr slots)

theorem offset (i : Fin layout.batches) (j : Fin (layout.width i)) :
    (partition ⟨i, j⟩).val =
      (∑ k : Fin i.val, layout.width (Fin.castLE i.isLt.le k)) + j.val :=
  finSigmaFinEquiv_apply _

theorem sufficient_tags : ∀ i, layout.width i + layout.radius i ≤ 32 := by decide +kernel

/-- A concrete CTIDH session law over the CSIDH-512 curve domain. -/
noncomputable def scheme (T : CSIDH.Correspondence params) : Instance :=
  Concrete.scheduled partition T

/-- Exact number of private vectors in this layout. -/
def vectors : ℕ :=
  117548972154464514951404148603655664069573160966219704127877743295653803851641

theorem card : Fintype.card layout.Secret = vectors := by
  rw [Count.layout]
  decide +kernel

theorem size : 2 ^ 256 ≤ Fintype.card layout.Secret := by
  rw [card]
  decide +kernel

end CTIDH.Level512
