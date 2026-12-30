module

public import Foundation.Isogeny.CTIDH.Sort

/-!
# Rejection steps in the CTIDH sampler

A trial returns an accepted value or a retry flag. Independent repetitions
preserve the uniform law conditional on success at every finite cutoff.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

namespace CTIDH
noncomputable section

variable {X Y : Type}

/-- Retain the original proposal exactly when the check succeeds. -/
def accept (ok : X → Prop) [DecidablePred ok] (f : {x // ok x} ≃ Y) (x : X) : Option Y :=
  if h : ok x then some (f ⟨x, h⟩) else none

theorem accepted_mass [Fintype X] [Nonempty X] (ok : X → Prop) [DecidablePred ok]
    (f : {x // ok x} ≃ Y) (y : Y) :
    ((uniform X).map (accept ok f)) (some y) = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_eq_single (f.symm y).val]
  · simp [accept, (f.symm y).property, uniform]
  · intro x ne
    have he : some y ≠ accept ok f x := by
      unfold accept
      split
      · intro h
        apply ne
        have := congrArg f.symm (Option.some.inj h)
        simpa using (congrArg Subtype.val this).symm
      · simp
    simp [he]

/-- Stop on the first success. Exhaustion returns none. -/
def retry (trial : PMF (Option Y)) : ℕ → PMF (Option Y)
  | 0 => PMF.pure none
  | k + 1 => trial.bind fun
      | some y => PMF.pure (some y)
      | none => retry trial k

namespace retry

variable [Fintype Y] (trial : PMF (Option Y))

theorem failure (k : ℕ) : retry trial k none = trial none ^ k := by
  induction k with
  | zero => simp [retry]
  | succ k ih =>
    rw [retry, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
    simp [PMF.pure_apply, ih, pow_succ', mul_comm]

theorem success (k : ℕ) (y : Y) :
    retry trial (k + 1) (some y) = trial none * retry trial k (some y) + trial (some y) := by
  classical
  rw [retry, PMF.bind_apply, tsum_fintype, Fintype.sum_option]
  simp [PMF.pure_apply, mul_ite]

theorem uniform_success [Nonempty Y] (h : ∀ y z, trial (some y) = trial (some z))
    (k : ℕ) (y : Y) :
    retry trial k (some y) = (1 - trial none ^ k) * uniform Y y := by
  classical
  have eq (z : Y) : retry trial k (some y) = retry trial k (some z) := by
    induction k with
    | zero => simp [retry, PMF.pure_apply]
    | succ k ih => rw [success, success, ih, h y z]
  have total := (retry trial k).tsum_coe
  rw [tsum_fintype, Fintype.sum_option, failure] at total
  have hn : trial none ^ k ≠ ⊤ := by
    rw [← failure]
    exact PMF.apply_ne_top _ _
  have mass : 1 - trial none ^ k = (Fintype.card Y : ℝ≥0∞) * retry trial k (some y) := by
    calc
      _ = ∑ z, retry trial k (some z) := by
        rw [← total, ENNReal.add_sub_cancel_left hn]
      _ = ∑ _ : Y, retry trial k (some y) :=
        Finset.sum_congr rfl fun z _ => (eq z).symm
      _ = _ := by simp [nsmul_eq_mul]
  rw [mass, mul_comm, show uniform Y = PMF.uniformOfFintype Y from rfl,
    PMF.uniformOfFintype_apply, ENNReal.inv_mul_cancel_left
      (by exact_mod_cast Fintype.card_ne_zero) (by simp)]

theorem uniform_accepted [Fintype X] [Nonempty X] [Nonempty Y]
    (ok : X → Prop) [DecidablePred ok] (f : {x // ok x} ≃ Y) (k : ℕ) (y : Y) :
    let p := (uniform X).map (accept ok f)
    retry p k (some y) = (1 - p none ^ k) * uniform Y y := by
  apply uniform_success
  intro y z
  rw [accepted_mass, accepted_mass]

end retry
end
end CTIDH
