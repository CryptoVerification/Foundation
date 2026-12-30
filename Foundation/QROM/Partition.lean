module

public import Foundation.QROM.Reprogram

/-!
# Partition of the winning event and normalization of the measured game
-/

@[expose] public section

namespace QROM.Program

open FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {I W M Sig : Type} {b : Nat} [Fintype I] [Fintype W]
  (H : I → BitVec b) (signer : M → PMF Sig)

/-- Only the signer responses on messages other than the selected message matter. -/
theorem signer_congr (other : M → PMF Sig) (target : M) (verify : M → Sig → Bool)
    (only : ∀ m σ, verify m σ = true → m = target)
    (same : ∀ m, m ≠ target → signer m = other m)
    (p : Program I b W M Sig) (log : List M) (ψ : Basis I b W → ℂ) :
    score H signer verify p log ψ = score H other verify p log ψ := by
  have zero (s : M → PMF Sig) (k : Program I b W M Sig) (l : List M)
      (hl : target ∈ l) (v : Basis I b W → ℂ) : score H s verify k l v = 0 := by
    induction k generalizing l v with
    | submit m σ =>
      rw [score]
      split
      · rfl
      next hm =>
        have bad : verify m σ ≠ true := fun e => hm ((only m σ e).symm ▸ hl)
        simp [bad]
    | gate _ _ ih | query _ ih => exact ih _ hl _
    | measure _ _ ih => simp [score, fun i => ih i l hl]
    | draw _ _ ih => simp [score, fun i => ih i l hl]
    | sign m _ ih => simp [score, fun i => ih i (m :: l) (List.mem_cons_of_mem _ hl)]
  induction p generalizing log ψ with
  | submit => rfl
  | gate _ _ ih | query _ ih => exact ih _ _
  | measure _ _ ih | draw _ _ ih => simp only [score, ih]
  | sign m k ih =>
    by_cases h : m = target
    · subst m
      simp [score, fun s σ => zero s (k σ) (target :: log) (by simp)]
    · simp only [score, same m h, ih]

/-- Split success by the unique address recovered from an accepted submission. -/
theorem partition (verify : M → Sig → Bool) (test : I → M → Sig → Bool)
    (split : ∀ m σ, (∑ i, if test i m σ then (1 : ℝ≥0∞) else 0) =
      if verify m σ then 1 else 0)
    (p : Program I b W M Sig) (log : List M) (ψ : Basis I b W → ℂ) :
    ∑ i, score H signer (test i) p log ψ = score H signer verify p log ψ := by
  induction p generalizing log ψ with
  | submit m σ =>
    by_cases hm : m ∈ log
    · simp [score, hm]
    simpa only [score, hm, ↓reduceIte, Finset.sum_mul, ite_mul, one_mul, zero_mul] using
      congrArg (fun a => a * mass ψ) (split m σ)
  | gate _ _ ih | query _ ih => exact ih _ _
  | measure l k ih => simp only [score]; rw [Finset.sum_comm]; simp only [ih]
  | draw μ k ih | sign _ k ih =>
    simp only [score]
    rw [← mean_sum]
    simp only [ih]

/-- The sum over all measured inputs and all positions is bounded by the
number of slots. No dependence on the size of the oracle domain remains. -/
theorem cuts_le (c : BitVec b) (test : I → M → Sig → Bool)
    (disjoint : ∀ m σ i j, test i m σ = true → test j m σ = true → i = j)
    (p : Program I b W M Sig) (q : Nat) (hq : p.Queries q)
    (log : List M) (ψ : Basis I b W → ℂ) :
    ∑ i, cuts H i c signer (test i) p log ψ ≤ slots q * mass ψ := by
  induction p generalizing log ψ q with
  | submit m σ =>
    simp only [cuts, score]
    by_cases yes : ∃ i, test i m σ = true
    · obtain ⟨i, hi⟩ := yes
      rw [Finset.sum_eq_single i]
      · simp [hi]
        split <;> simp [le_mul_of_one_le_left' (a := mass ψ)
          (show (1 : ℝ≥0∞) ≤ slots q by exact_mod_cast slots_pos q)]
      · intro j _ ne
        have h : test j m σ ≠ true := fun hj => ne (disjoint m σ j i hj hi)
        simp [h]
      · simp
    · push Not at yes
      simp [yes]
  | gate g k ih => exact (ih q hq log _).trans (by rw [g.preserves])
  | query k ih =>
    rw [Queries] at hq
    cases q with
    | zero => omega
    | succ q =>
      simp only [cuts, Finset.sum_add_distrib]
      have aux (f : I → I → BitVec b) :
          ∑ i, score (Function.update H i c) signer (test i) k log
            ((oracle (f i)).act (project Prod.fst i ψ)) ≤ mass ψ := by
        rw [← measurement Prod.fst ψ]
        exact Finset.sum_le_sum fun i _ => (score_le _ _ _ _ _ _).trans
          ((oracle (f i)).preserves _).le
      apply (add_le_add (ih q hq.2 log _) (add_le_add
        (aux fun i => Function.update H i c) (aux fun _ => H))).trans
      rw [Gate.preserves, show slots (q + 1) = slots q + 2 by unfold slots; omega,
        Nat.cast_add, add_mul, Nat.cast_ofNat, two_mul]
  | measure l k ih =>
    simp only [cuts]
    rw [Finset.sum_comm, ← measurement l ψ, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => ih y _ (hq y) _ _
  | draw μ k ih | sign _ k ih =>
    simp only [cuts]
    rw [← mean_sum]
    exact (mean_mono _ fun y => ih y _ (hq y) _ _).trans (mean_const _ _).le

end
end QROM.Program
