module

public import Foundation.Isogeny.CTIDH.Bars

/-!
# CTIDH word sorting

An accepted vector of upper bits is an injection. Relabeling its inputs
acts transitively first on sorting permutations, then on fixed-weight masks.
-/

@[expose] public section

open Foundation.Probability
open scoped ENNReal

namespace CTIDH
noncomputable section

theorem uniform_of_balanced {X Y : Type}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (f : X → Y)
    (h : ∀ b c, ∃ e : Equiv.Perm X, ∀ x, f x = b ↔ f (e x) = c) :
    (uniform X).map f = uniform Y := by
  classical
  let p := (uniform X).map f
  have k (b c : Y) : p b = p c := by
    obtain ⟨e, he⟩ := h b c
    unfold p
    rw [PMF.map_apply, PMF.map_apply, ← e.symm.tsum_eq]
    apply tsum_congr
    intro x
    have ha : b = f (e.symm x) ↔ c = f x := by
      rw [eq_comm, he, e.apply_symm_apply, eq_comm]
    simp [uniform, ha]
  ext y
  have mul : (Fintype.card Y : ℝ≥0∞) * p y = 1 := by
    calc
      _ = ∑ _ : Y, p y := by simp [nsmul_eq_mul]
      _ = ∑ z : Y, p z := Finset.sum_congr rfl fun z _ => k y z
      _ = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [show uniform Y = PMF.uniformOfFintype Y from rfl, PMF.uniformOfFintype_apply]
  change p y = (Fintype.card Y : ℝ≥0∞)⁻¹
  rw [← ENNReal.inv_mul_cancel_left (b := p y) (a := (Fintype.card Y : ℝ≥0∞))
    (by exact_mod_cast Fintype.card_ne_zero) (by simp), mul, mul_one]

/-- Upper bits of the words after rejecting duplicate tags. -/
abbrev Tags (a B : ℕ) := Fin a ↪ Fin B

namespace Tags
variable {a B : ℕ}

/-- Input relabeling preserves the collision check. -/
def relabel (π : Equiv.Perm (Fin a)) : Equiv.Perm (Tags a B) where
  toFun w := π.toEmbedding.trans w
  invFun w := π.symm.toEmbedding.trans w
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

/-- Permutation putting the words in increasing order. -/
def rank (w : Tags a B) := Tuple.sort (⇑w)

theorem rank_relabel (π : Equiv.Perm (Fin a)) (w : Tags a B) :
    π * rank (relabel π w) = rank w := by
  apply Equiv.ext
  intro i
  apply w.injective
  exact congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := ⇑w) (σ := π)) i

theorem rank_uniform [Nonempty (Tags a B)] :
    (uniform (Tags a B)).map rank = uniform (Equiv.Perm (Fin a)) := by
  apply uniform_of_balanced
  intro σ τ
  refine ⟨relabel (σ * τ⁻¹), fun w => ?_⟩
  conv_rhs => rw [← mul_right_inj (σ * τ⁻¹), rank_relabel,
    mul_assoc, inv_mul_cancel, mul_one]

end Tags

namespace Mask
variable {n m : ℕ}

/-- Place all marks before all padding bits. -/
def initial (n m : ℕ) : Mask n m :=
  ⟨Bars.tuple (List.replicate n true ++ List.replicate m false) (by simp), by
    rw [Bars.ofFn_tuple]
    simp [List.count_replicate]⟩

/-- Read the marks in the order supplied by sorting the collision-free tags. -/
def permute (n m : ℕ) (π : Equiv.Perm (Fin (n + m))) : Mask n m :=
  let w := initial n m
  let p := π.ofFn_comp_perm w.val
  ⟨w.val ∘ π, (p.count_eq true).trans w.property.1, (p.count_eq false).trans w.property.2⟩

theorem transitive (v w : Mask n m) :
    ∃ π : Equiv.Perm (Fin (n + m)), v.val ∘ π = w.val := by
  have p : (List.ofFn v.val).Perm (List.ofFn w.val) := by
    apply List.perm_iff_count.mpr
    intro b
    cases b
    · exact v.property.2.trans w.property.2.symm
    · exact v.property.1.trans w.property.1.symm
  have q := ((Tuple.sort v.val).ofFn_comp_perm v.val).trans
    (p.trans ((Tuple.sort w.val).ofFn_comp_perm w.val).symm)
  have e := List.ofFn_injective (q.eq_of_pairwise'
    (Tuple.monotone_sort v.val).sortedLE_ofFn.pairwise
    (Tuple.monotone_sort w.val).sortedLE_ofFn.pairwise)
  refine ⟨Tuple.sort v.val * (Tuple.sort w.val)⁻¹, ?_⟩
  funext i
  simpa [Function.comp_def] using congrFun e ((Tuple.sort w.val).symm i)

theorem permute_uniform (n m : ℕ) :
    (uniform (Equiv.Perm (Fin (n + m)))).map (permute n m) = uniform (Mask n m) := by
  apply uniform_of_balanced
  intro v w
  obtain ⟨π, h⟩ := transitive v w
  refine ⟨Equiv.mulRight π, fun σ => ?_⟩
  rw [Subtype.ext_iff, Subtype.ext_iff, ← h]
  change (initial n m).val ∘ σ = v.val ↔ ((initial n m).val ∘ σ) ∘ π = v.val ∘ π
  exact ⟨fun e => congrArg (· ∘ π) e, fun e => π.surjective.injective_comp_right e⟩

end Mask

/-- Decode the sorted bottom bits, discarding the unused final run. -/
def magnitudes (n m : ℕ) {B : ℕ} (tags : Tags (n + m) B) : Magnitude n m :=
  Bars.decode (Mask.permute n m (Tags.rank tags))

theorem magnitudes_uniform (n m B : ℕ) [Nonempty (Tags (n + m) B)] :
    (uniform (Tags (n + m) B)).map (magnitudes n m) = uniform (Magnitude n m) := by
  change (uniform _).map ((Bars.equiv n m) ∘ (Mask.permute n m ∘ Tags.rank)) = _
  rw [← PMF.map_comp, ← PMF.map_comp, Tags.rank_uniform, Mask.permute_uniform, uniform_map_equiv]

end
end CTIDH
