module

public import Foundation.QROM.Reprogram

/-!
# One-way to hiding with classical side queries

The exposure is the sum of the probabilities of measuring a marked address
at successive coherent queries in the unchanged experiment. The comparison
has a free positive integer weight, so that no real square root is needed.
-/

@[expose] public section

namespace QROM.Program

open FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {I W M Sig : Type} {b : Nat} [Fintype I] [Fintype W]
  (H : I → BitVec b) (side : M → PMF Sig) (mark : I → Bool)

/-- Total query weight on a set of addresses, counted before the answer. -/
def exposure : Program I b W M Sig → (Basis I b W → ℂ) → ℝ≥0∞
  | .submit .., _ => 0
  | .gate g k, ψ => exposure k (g.act ψ)
  | .query k, ψ => mass (project (mark ∘ Prod.fst) true ψ) + exposure k ((oracle H).act ψ)
  | @measure _ _ _ _ _ _ _ Y _ label k, ψ =>
    ∑ y : Y, exposure (k y) (project label y ψ)
  | .draw μ k, ψ => mean μ fun y => exposure (k y) ψ
  | .sign m k, ψ => mean (side m) fun y => exposure (k y) ψ

theorem exposure_le (p : Program I b W M Sig) (q : Nat) (hq : p.Queries q)
    (ψ : Basis I b W → ℂ) : p.exposure H side mark ψ ≤ q * mass ψ := by
  induction p generalizing q ψ with
  | submit => simp [exposure]
  | gate g k ih => exact (ih q hq _).trans (by rw [g.preserves])
  | query k ih =>
    rw [Queries] at hq
    cases q with
    | zero => omega
    | succ q =>
      have part : mass (project (mark ∘ Prod.fst) true ψ) ≤ mass ψ := by
        rw [← measurement (mark ∘ Prod.fst) ψ]
        exact Finset.single_le_sum (f := fun y => mass (project (mark ∘ Prod.fst) y ψ))
          (fun _ _ => zero_le) (Finset.mem_univ true)
      exact (add_le_add part (ih q hq.2 _)).trans (by
        rw [Gate.preserves, Nat.cast_succ, add_mul, one_mul, add_comm])
  | measure l k ih =>
    simp only [exposure]
    rw [← measurement l ψ, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => ih y q (hq y) _
  | draw μ k ih | sign _ k ih =>
    simp only [exposure]
    exact (mean_mono _ fun y => ih y q (hq y) _).trans (mean_const _ _).le

variable (G : I → BitVec b) (agree : ∀ i, mark i = false → H i = G i)

include agree in
private theorem hybrid (ψ : Basis I b W → ℂ) :
    let P := project (mark ∘ Prod.fst) true ψ
    (oracle G).act ψ = (oracle H).act ψ + (oracle G).act P - (oracle H).act P := by
  funext z
  change ψ (xor G z) = ψ (xor H z) + project (mark ∘ Prod.fst) true ψ (xor G z) -
    project (mark ∘ Prod.fst) true ψ (xor H z)
  cases h : mark z.1 with
  | true => simp [project, xor, h]
  | false => simp [project, xor, h, agree _ h]

private theorem step {m r : Nat} {a d x y z u : ℝ≥0∞} (hr : 0 < r)
    (quad : r * d ≤ (r + 2 : ℝ≥0∞) * (a + r * (x + y)))
    (rec : m * a ≤ r * z) (hx : x ≤ u) (hy : y ≤ u) :
    m * d ≤ (r + 2 : ℝ≥0∞) * (z + m * (u + u)) := by
  apply (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr hr.ne')
    (ENNReal.natCast_ne_top r)).mp
  rw [mul_left_comm (r : ℝ≥0∞) m d]
  apply (mul_le_mul_right quad (m : ℝ≥0∞)).trans
  rw [mul_left_comm (m : ℝ≥0∞) (r + 2), mul_left_comm (r : ℝ≥0∞) (r + 2),
    mul_add, mul_add (r : ℝ≥0∞) z, mul_left_comm (m : ℝ≥0∞) r]
  gcongr

include agree in
/-- Compare two oracles differing only at marked inputs. Only the original
oracle occurs in the exposure term, including on all adaptive branches. -/
theorem one_way_to_hiding (test : M → Sig → Bool) (p : Program I b W M Sig) (q : Nat)
    (hq : p.Queries q) (log : List M) (ψ : Basis I b W → ℂ) (m : Nat) (hm : 0 < m) :
    m * score G side test p log ψ ≤ ((m + 2 * q : Nat) : ℝ≥0∞) *
      (score H side test p log ψ + m * (p.exposure H side mark ψ + p.exposure H side mark ψ)) := by
  induction p generalizing q log ψ with
  | submit =>
    simp only [exposure, add_zero, mul_zero, score]
    exact mul_le_mul_left (by exact_mod_cast Nat.le_add_right m (2 * q)) _
  | gate g k ih => exact ih q hq _ _
  | query k ih =>
    rw [Queries] at hq
    cases q with
    | zero => omega
    | succ q =>
      rw [score, score, exposure, hybrid H mark G agree ψ]
      rw [show m + 2 * (q + 1) = m + 2 * q + 2 by omega, Nat.cast_add, Nat.cast_ofNat,
        add_add_add_comm, add_comm (_ + _) (_ + _), mul_add (m : ℝ≥0∞), ← add_assoc]
      refine step (by omega) (quadratic G side test k log (m + 2 * q) _ _ _)
        (ih q hq.2 _ _) ?_ ?_
      · exact (score_le _ _ _ _ _ _).trans (Gate.preserves _ _).le
      · exact (score_le _ _ _ _ _ _).trans (Gate.preserves _ _).le
  | measure l k ih =>
    simp only [score, exposure, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => ih y q (hq y) _ _
  | draw μ k ih | sign _ k ih =>
    simp only [score, exposure, ← mean_add, scale]
    exact mean_mono _ fun y => ih y q (hq y) _ _

end
end QROM.Program
