module

public import Foundation.Crypto.Diagram.Normalize
public import Foundation.Symmetric.PRG.Polygraph
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Shared charges and per-branch charges

Tests for the distinction between shared and per-branch charges.
-/

@[expose] public section

namespace Foundation.Examples.LossRefinement

open CryptoLogic
open scoped ENNReal
noncomputable section

theorem affine_gap (d : ℝ≥0∞) (n : Nat) :
    let L := AdvantageBound.affine (fun _ => 2) (fun _ => d)
    L.eval n (d + d) = 5 * d ∧ L.eval n d + L.eval n d = 6 * d := by
  simp only [AdvantageBound.affine, Nat.cast_ofNat]
  constructor <;> ring

theorem sixteenths (n : Nat) :
    let d := (16 : ℝ≥0∞)⁻¹
    let L := AdvantageBound.affine (fun _ => 2) (fun _ => d)
    L.eval n (d + d) < L.eval n d + L.eval n d := by
  dsimp only
  rw [(affine_gap _ n).1, (affine_gap _ n).2]
  apply (ENNReal.mul_lt_mul_iff_left _ _).mpr
  · norm_num
  · exact ENNReal.inv_ne_zero.mpr (by norm_num)
  · exact ENNReal.inv_ne_top.mpr (by norm_num)

/-- Even a bounded monotone function can require a strictly larger
estimate when applied once to the sum. -/
def threshold : AdvantageBound where
  eval _ x := if x ≤ 1 then 0 else 1
  monotone _ := by
    intro x y h
    dsimp only
    by_cases small : x ≤ 1
    · rw [if_pos small]
      exact bot_le
    · have large : ¬ y ≤ 1 := fun hy => small (h.trans hy)
      rw [if_neg small, if_neg large]

theorem monotone_does_not_distribute : ¬ threshold.Subadditive := by
  intro h
  have bad := h 0 1 1
  norm_num [threshold] at bad

def leaf : LossTree 1 := .hypothesis 0

theorem after_cut {k : Nat} (r : Fin 1 → LossTree k) (a : Nat → Nat) (δ : Nat → ℝ≥0∞) :
    (LossTree.unary (.affine a δ) (leaf.sum leaf)).substitute r ≤
      ((leaf.unary (.affine a δ)).sum (leaf.unary (.affine a δ))).substitute r :=
  LossTree.substitute_mono
    (LossTree.shared_le_separate (AdvantageBound.affine_subadditive a δ) leaf leaf) le_rfl

/-- This uses the loss of the actual registered PRG diagram. Its two
occurrences of the same hypothesis cannot be contracted to one. -/
theorem prg_no_contraction (G : Foundation.Symmetric.Generator)
    (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal) :
    ¬ Crypto.Diagram.loss
      (Foundation.Symmetric.Generator.Polygraph.interpretation G time F)
      Foundation.Symmetric.Generator.Polygraph.proof ≤ leaf := by
  intro h
  have bad := h (fun _ _ => 1) 0
  rw [Foundation.Symmetric.Generator.Polygraph.loss] at bad
  change 2 * (1 : ℝ≥0∞) ≤ 1 at bad
  norm_num at bad

end
end Foundation.Examples.LossRefinement
