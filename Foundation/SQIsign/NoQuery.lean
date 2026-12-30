module

public import Foundation.SQIsign.QuantumSecurity
public import Foundation.SQIsign.Bounds

/-!
# Zero coherent queries

Even an unrestricted local strategy with adaptive signing access must guess
the challenge at a fresh address. No computational assumption is needed.
-/

@[expose] public section

namespace SQIsign.Suite

open QROM QROM.Program FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable (S : Suite) {M W : Type} [Fintype S.Curve] [Fintype M] [Fintype W]

private theorem guessing (x : S.Key) (H : S.Curve × M → S.Challenge)
    (signer : M → PMF S.Signature) (p : S.Quantum M W) (hq : p.Queries 0)
    (log : List M) (ψ : S.Register M W → ℂ) :
    (∑ z : S.Challenge × (S.Curve × M),
      cuts H z.2 z.1 signer (S.opening x z.2 z.1) p log ψ) ≤ mass ψ := by
  induction p generalizing log ψ with
  | submit m σ =>
    cases he : S.recover x σ with
    | none => simp [cuts, score, opening, he]
    | some a =>
      rw [Finset.sum_eq_single (σ.1, (a, m))]
      · by_cases hm : m ∈ log <;> simp [hm, cuts, score, opening, he]
      · rintro ⟨c, i⟩ _ ne
        have no : S.opening x i c m σ ≠ true := by
          intro yes
          obtain ⟨e, h⟩ := of_decide_eq_true yes
          rw [he, Option.map_some] at e
          exact ne (Prod.ext h.symm (Option.some.inj e).symm)
        simp [cuts, score, no]
      · simp
  | gate g k ih => exact (ih hq _ _).trans (g.preserves _).le
  | query => simp [Queries] at hq
  | measure l k ih =>
    simp only [cuts]
    rw [Finset.sum_comm, ← measurement l ψ]
    exact Finset.sum_le_sum fun y _ => ih y (hq y) _ _
  | draw μ k ih | sign _ k ih =>
    simp only [cuts]
    rw [← mean_sum]
    exact (mean_mono _ fun y => ih y (hq y) _ _).trans (mean_const _ _).le

/-- Without coherent queries only the submission slot remains. -/
theorem no_query (idle : S.Register M W) (A : S.Key → S.Quantum M W)
    (budget : ∀ x, (A x).Queries 0) :
    S.quantumWin idle A ≤ ((2 ^ S.params.bits : Nat) : ℝ≥0∞)⁻¹ := by
  apply (S.quantum_bound idle A 0 budget).trans
  simp only [Nat.mul_zero, Nat.zero_add, one_pow, Nat.cast_one, one_mul]
  rw [← S.knowledgeError]
  have avg {X : Type} (μ : PMF X) {f : X → ℝ≥0∞} {a} (h : ∀ x, f x ≤ a) :
      mean μ f ≤ a := (mean_mono μ h).trans (mean_const μ _).le
  apply avg
  intro k
  simp only [identify, slots, Nat.mul_zero, Nat.zero_add, Nat.cast_one, inv_one, one_mul]
  apply avg
  intro H
  have h := S.guessing k.1 H (fun m => (S.sign k.1 k.2 m).run H) (A k.1)
    (budget k.1) [] (ket idle)
  rw [Fintype.sum_prod_type, mass_ket] at h
  simp only [mean, Kernel.wp, Kernel.state, uniform, PMF.uniformOfFintype_apply,
    tsum_fintype, ← Finset.mul_sum]
  exact (mul_le_mul_right h _).trans (by rw [mul_one]; exact le_rfl)

end
end SQIsign.Suite

namespace SQIsign

/-- Information-theoretic security when the adversary has only signing access. -/
theorem signing_only (S : Nat → Suite) (M W : Nat → Type) [∀ n, Fintype (S n).Curve]
    [∀ n, Fintype (M n)] [∀ n, Fintype (W n)]
    (bits : ∀ᶠ n in Filter.atTop, n ≤ (S n).params.bits)
    (idle : ∀ n, (S n).Register (M n) (W n))
    (A : ∀ n, (S n).Key → (S n).Quantum (M n) (W n))
    (budget : ∀ n x, (A n x).Queries 0) :
    Negligible (fun n => (S n).quantumWin (idle n) (A n)) := by
  refine Negligible.mono (fun n => ?_) (challenge_negligible S bits)
  rw [Suite.knowledgeError]
  exact (S n).no_query (idle n) (A n) (budget n)

end SQIsign
