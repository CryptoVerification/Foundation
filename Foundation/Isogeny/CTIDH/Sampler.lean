module

public import Foundation.Isogeny.CTIDH.Retry
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One CTIDH key-generation batch

The two restart conditions are collisions of upper bits and negative zero.
No counting approximation is used for either condition.
-/

@[expose] public section

open Foundation.Probability Filter Topology
open scoped ENNReal

namespace CTIDH
noncomputable section

variable {n m B : ℕ}

/-- Signed vectors in the integer one-norm ball. -/
abbrev Ball (n m : ℕ) := {e : Fin n → ℤ // ∑ i, (e i).natAbs ≤ m}

/-- Reject a negative sign attached to a zero coordinate. -/
def canonical (p : Magnitude n m × (Fin n → Bool)) : Prop :=
  ∀ i, p.2 i = true → p.1.val i ≠ 0

instance : DecidablePred (canonical (n := n) (m := m)) :=
  fun p => inferInstanceAs (Decidable (∀ i, p.2 i = true → p.1.val i ≠ 0))

/-- Unique signed encoding after excluding negative zero. -/
def signed (n m : ℕ) :
    {p : Magnitude n m × (Fin n → Bool) // canonical p} ≃ Ball n m where
  toFun p :=
    ⟨fun i => if p.val.2 i then -(p.val.1.val i : ℤ) else (p.val.1.val i : ℤ), by
      simpa [apply_ite Int.natAbs] using p.val.1.property⟩
  invFun e :=
    ⟨(⟨fun i => (e.val i).natAbs, e.property⟩, fun i => decide (e.val i < 0)),
      fun i h => by
        have : e.val i < 0 := of_decide_eq_true h
        change (e.val i).natAbs ≠ 0
        omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [apply_ite Int.natAbs]
    · funext i
      have h := p.property i
      cases hsg : p.val.2 i
      · simp [hsg]
      · have hp := h hsg
        simp [hsg]
        omega
  right_inv e := by
    apply Subtype.ext
    funext i
    simp only [decide_eq_true_eq]
    split <;> omega

instance : Nonempty (Ball n m) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Fintype (Ball n m) := Fintype.ofEquiv _ (signed n m)

/-- All words drawn before collision rejection, omitting the overwritten low bits. -/
abbrev Words (a B : ℕ) := Fin a → Fin B

/-- Reject repeated upper bits, keeping the injective vector unchanged. -/
def distinctTags (a B : ℕ) : {w : Words a B // Function.Injective w} ≃ Tags a B where
  toFun w := ⟨w.val, w.property⟩
  invFun t := ⟨⇑t, t.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
/-- First stage of one attempt. Here B is two to the number of upper bits. -/
def drawTags (a B : ℕ) [NeZero B] : PMF (Option (Tags a B)) :=
  (uniform (Words a B)).map (accept Function.Injective (distinctTags a B))

/-- Draw independent signs after sorting, then reject negative zero. -/
def finish (n m : ℕ) (tags : Tags (n + m) B) : PMF (Option (Ball n m)) :=
  (uniform (Fin n → Bool)).map fun signs =>
    accept canonical (signed n m) (magnitudes n m tags, signs)

/-- One complete attempt, including both rejection flags. -/
def trial (n m B : ℕ) [NeZero B] : PMF (Option (Ball n m)) :=
  (drawTags (n + m) B).bind fun
    | none => PMF.pure none
    | some tags => finish n m tags

theorem finish_uniform [Nonempty (Tags (n + m) B)] :
    (uniform (Tags (n + m) B)).bind (finish n m) =
      (uniform (Magnitude n m × (Fin n → Bool))).map (accept canonical (signed n m)) := by
  rw [← uniform_pair, ← magnitudes_uniform n m B, PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_comp, Function.comp_def]
  rfl

theorem drawTags_success {a : ℕ} [NeZero B] [Nonempty (Tags a B)] (t : Tags a B) :
    drawTags a B (some t) = (1 - drawTags a B none) * uniform (Tags a B) t := by
  have h : ∀ u v, drawTags a B (some u) = drawTags a B (some v) := by
    intro u v
    unfold drawTags
    rw [accepted_mass, accepted_mass]
  simpa [retry.success, retry, PMF.pure_apply] using
    retry.uniform_success (drawTags a B) h 1 t

theorem trial_mass [NeZero B] [Nonempty (Tags (n + m) B)] (y : Ball n m) :
    trial n m B (some y) = (1 - drawTags (n + m) B none) *
      (Fintype.card (Magnitude n m × (Fin n → Bool)) : ℝ≥0∞)⁻¹ := by
  classical
  rw [← accepted_mass canonical (signed n m) y, ← finish_uniform (B := B)]
  rw [trial, PMF.bind_apply, tsum_fintype, Fintype.sum_option, PMF.bind_apply, tsum_fintype]
  simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, mul_zero, zero_add,
    drawTags_success, mul_assoc, Finset.mul_sum]

theorem trial_uniform [NeZero B] (size : n + m ≤ B) (k : ℕ) (y : Ball n m) :
    retry (trial n m B) k (some y) =
      (1 - trial n m B none ^ k) * uniform (Ball n m) y := by
  let : Nonempty (Tags (n + m) B) := ⟨Fin.castLEEmb size⟩
  apply retry.uniform_success
  intro v w
  rw [trial_mass, trial_mass]

theorem failure_lt_one {Y : Type} [Fintype Y] (p : PMF (Option Y))
    (y : Y) (hy : p (some y) ≠ 0) : p none < 1 := by
  have total := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_option] at total
  have h : (∑ z, p (some z)) ≠ 0 :=
    (lt_of_lt_of_le (pos_of_ne_zero hy)
      (Finset.single_le_sum (f := fun z => p (some z)) (fun _ _ => zero_le)
        (Finset.mem_univ y))).ne'
  exact (ENNReal.lt_add_right (PMF.apply_ne_top _ _) h).trans_eq total

theorem trial_failure_lt_one (n m B : ℕ) [NeZero B] (size : n + m ≤ B) :
    trial n m B none < 1 := by
  let tags := Fin.castLEEmb size
  let _ : Nonempty (Tags (n + m) B) := ⟨tags⟩
  have h : drawTags (n + m) B none < 1 := by
    apply failure_lt_one _ tags
    unfold drawTags
    rw [accepted_mass]
    simp
  apply failure_lt_one _ (Classical.choice inferInstance)
  rw [trial_mass]
  exact mul_ne_zero (tsub_pos_of_lt h).ne'
    (by rw [ENNReal.inv_ne_zero]; exact ENNReal.natCast_ne_top _)

theorem trial_terminates (n m B : ℕ) [NeZero B] (size : n + m ≤ B) :
    Tendsto (fun k => retry (trial n m B) k none) atTop (𝓝 0) := by
  simp_rw [retry.failure]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (trial_failure_lt_one n m B size)

theorem trial_limit [NeZero B] (size : n + m ≤ B) (y : Ball n m) :
    Tendsto (fun k => retry (trial n m B) k (some y)) atTop
      (𝓝 (uniform (Ball n m) y)) := by
  simp_rw [trial_uniform size]
  have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
    (trial_terminates n m B size) (Or.inl ENNReal.one_ne_top)
  have hm := ENNReal.Tendsto.mul_const (b := uniform (Ball n m) y) h
    (Or.inr (PMF.apply_ne_top _ _))
  simpa [retry.failure] using hm

end
end CTIDH
