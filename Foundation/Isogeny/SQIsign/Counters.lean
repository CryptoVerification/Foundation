module

public import Foundation.Isogeny.SQIsign.Hints.Existence
public import Foundation.Isogeny.SQIsign.Index
public import Foundation.Isogeny.SQIsign.Frobenius
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A sufficient character sum estimate for successful hint generation

The two character sums and their correlation control the number of
accepted counters in Algorithm 4.94. A zero of the curve polynomial
can only increase that count. No independence of the tests is assumed.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus

variable {p : Nat} [m : Modulus p]

/-- Counters before the first repeated residue. -/
def counters (p : Nat) := Finset.Ico 1 p

/-- No restriction on the denominator in the non-square branch. -/
noncomputable def guardChar (A : K p) (h : Nat) : ℤ :=
  if flag A then quadraticChar (ZMod p) (1 + (h : ZMod p)^2) else 0

/-- Point test on the candidate abscissa. -/
noncomputable def pointChar (A : K p) (h : Nat) : ℤ :=
  quadraticChar (ZMod p) (norm (rhs A (first A h)))

private theorem test (A : K p) (h : Nat) :
    (1 - guardChar A h) * (1 + pointChar A h) ≤ if accepts A h then (4 : ℤ) else 0 := by
  have nz : (1 + (h : ZMod p)^2) ≠ 0 := by
    intro e
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_right e) m.residue
  have g := quadraticChar_one_iff_isSquare nz
  have g' := quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)
    (a := 1 + (h : ZMod p)^2)
  let t := norm (rhs A (first A h))
  have ht : quadraticChar (ZMod p) t ≤ 1 := by
    simp only [quadraticChar_apply, quadraticCharFun]
    split_ifs <;> decide
  have no (e : flag (rhs A (first A h)) = false) : pointChar A h = -1 := by
    rw [pointChar, quadraticChar_neg_one_iff_not_isSquare, ← square_correct]
    exact Bool.eq_false_iff.mp e
  have window : guardChar A h = 0 ∨ guardChar A h = 1 ∨ guardChar A h = -1 := by
    unfold guardChar
    split
    · by_cases z : IsSquare (1 + (h : ZMod p)^2)
      · exact .inr (.inl (g.mpr z))
      · exact .inr (.inr (g'.mpr z))
    · exact .inl rfl
  have ok : pointChar A h ≤ 1 := ht
  cases e : flag (rhs A (first A h)) with
  | false => simp [accepts, e, no e]
  | true =>
    rw [accepts, e, Bool.and_true]
    split
    · rcases window with z | z | z <;> rw [z] <;> omega
    · rename_i skip
      have h1 : flag A = true := by cases k : flag A <;> simp_all
      have h2 : square (1 + (h : ZMod p)^2) = true := by
        simpa [h1] using skip
      simp [guardChar, h1, g.mpr ((square_correct _).mp h2)]

/-- A quantitative estimate with the correlation term retained. -/
theorem count_lower (A : K p) :
    ((p - 1 : Nat) : ℤ) - (∑ h ∈ counters p, guardChar A h) +
      (∑ h ∈ counters p, pointChar A h) -
      (∑ h ∈ counters p, guardChar A h * pointChar A h) ≤
    4 * ((counters p).filter (fun h => accepts A h)).card := by
  have ht := Finset.sum_le_sum (s := counters p) (fun h _ => test A h)
  simp only [sub_mul, one_mul, mul_add, mul_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  have card : (counters p).card = p - 1 := by simp [counters]
  rw [card] at ht
  linarith

/-- Count u² = 1 + h² by mapping each solution to u+h. Its inverse
u−h is determined, so this injects into the p−1 nonzero field elements. -/
theorem guard_sum (A : K p) : (∑ h ∈ counters p, guardChar A h) ≤ 0 := by
  by_cases flagA : flag A = true
  · have odd : ringChar (ZMod p) ≠ 2 := by
      rw [ringChar.eq _ p]
      have := m.residue
      omega
    let roots (h : Nat) := {u : ZMod p | u ^ 2 = 1 + (h : ZMod p) ^ 2}.toFinset
    let S := (counters p).sigma (α := fun _ => ZMod p) roots
    let f (z : Σ _ : Nat, ZMod p) := z.2 + (z.1 : ZMod p)
    have facts (z : Σ _ : Nat, ZMod p) (h : z ∈ S) :
        z.1 < p ∧ f z * (z.2 - z.1) = 1 := by
      simp only [S, counters, roots, Finset.mem_sigma, Finset.mem_Ico, Set.mem_toFinset,
        Set.mem_ofPred_eq] at h
      exact ⟨h.1.2, by rw [show f z = z.2 + (z.1 : ZMod p) from rfl,
        ← sq_sub_sq, h.2, add_sub_cancel_right]⟩
    have bound : S.card ≤ (Finset.univ.erase (0 : ZMod p)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro z hz
        have ne : f z ≠ 0 := left_ne_zero_of_mul_eq_one (facts z hz).2
        simp [ne]
      · rintro ⟨h,u⟩ hu ⟨k,v⟩ hv he
        obtain ⟨hp,a⟩ := facts _ hu
        obtain ⟨kp,b⟩ := facts _ hv
        have nz := left_ne_zero_of_mul_eq_one a
        rw [← he] at b
        have eq := mul_left_cancel₀ nz (a.trans b.symm)
        change u - (h : ZMod p) = v - (k : ZMod p) at eq
        change u + (h : ZMod p) = v + (k : ZMod p) at he
        have two := Ring.two_ne_zero odd
        have e : (h : ZMod p) = k := by
          apply mul_left_cancel₀ two
          linear_combination he - eq
        have r := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt kp] at r
        change h = k at r
        subst k
        rw [add_right_cancel he]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at bound
    have count : (S.card : ℤ) ≤ ↑(p - 1 : Nat) := by exact_mod_cast bound
    have card : (counters p).card = p - 1 := by simp [counters]
    simp only [S, roots, Finset.card_sigma, Nat.cast_sum, quadraticChar_card_sqrts odd,
      Finset.sum_add_distrib, Finset.sum_const, card, nsmul_eq_mul, mul_one] at count
    simp only [guardChar, flagA, if_true]
    omega
  · simp [guardChar, flagA]

/-- The two remaining estimates after counting the denominator test. -/
structure Estimates (A : K p) (ε : ℤ) : Prop where
  /-- Candidate lifts to the curve. -/
  points : -ε ≤ ∑ h ∈ counters p, pointChar A h
  /-- Joint character, with no independence assumption. -/
  correlation : (∑ h ∈ counters p, guardChar A h * pointChar A h) ≤ ε
  /-- Total possible loss fits in the available counter range. -/
  small : 2 * ε < ((p - 1 : Nat) : ℤ)

theorem Estimates.witness {A : K p} {ε : ℤ} (h : Estimates A ε) :
    ∃ w, 0 < w ∧ w < p ∧ accepts A w = true := by
  have positive : 0 < ((counters p).filter (fun i => accepts A i)).card := by
    have := count_lower A
    have a := guard_sum A
    obtain ⟨b,c,d⟩ := h
    omega
  obtain ⟨w,mem⟩ := Finset.card_pos.mp positive
  simp only [Finset.mem_filter, counters, Finset.mem_Ico] at mem
  exact ⟨w, mem.1.1, mem.1.2, mem.2⟩

/-- Only the square branch needs a residual estimate. -/
def SearchBound (A : K p) := flag A = true → ∃ ε, Estimates A ε

theorem SearchBound.witness {A : K p} (bound : SearchBound A) :
    ∃ w, 0 < w ∧ w < p ∧ accepts A w = true := by
  cases e : flag A with
  | true => exact (bound e).choose_spec.witness
  | false => exact nonsquare_witness e

end SQIsign.Hints

namespace SQIsign.Deuring

open Isogeny Isogeny.Modulus Hints

/-- A successful modular root and sign draw determine the ideal. The
point action, geometric quotient, marked quotient and estimates are
the remaining inputs to this conditional KeyGen theorem. -/
theorem from_proposal {s : Parameters} [Modulus s.p] {k c b n r : Nat} {T : Base.Data}
    {B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))}
    (cert : Base.Verified s k c T B) (period : Base.Period c b) (small : 2 * c ≤ 2 ^ (k + 1))
    (pos : 0 < s.bits) (A : Field.Curve s.p) (nz : A.val ≠ 0)
    {G H D : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup D]
    (u : Rational (Points (0 : K s.p)) G) (v : Rational (Points A.val) H)
    (w : Rational (Other A.val) D)
    (ρ : Quat.order s.p →+* AddMonoid.End G) (realizes : Realizes u ρ)
    (odd : Odd n) (hr : r < n) (x : Fin n) (root : n ∣ r^2 + 4*x.val^2 + s.p)
    (sign : Bool) (φ : G →+ H) (onto : Function.Surjective φ)
    (ker : φ.ker = kernel ρ (Quat.inert s.p n x.val (Quat.ordinate n r sign)))
    (eq : ∀ P, v.frob (φ P) = φ (u.frob P))
    (π : H →+ D) (surj : Function.Surjective π) (comm : ∀ Q, w.frob (π Q) = π (v.frob Q))
    (bounds : SearchBound A.val) :
    let y := Quat.ordinate n r sign
    Nat.card (Quat.order s.p ⧸ (Quat.inert s.p n x.val y).toAddSubgroup) = n ^ 2 ∧
    (∀ z, z ∈ Quat.inert s.p n x.val y ↔
      ∃! a, Quat.entry s.p (Quat.lattice n x.val y a) = z) ∧
    ∃ (f : Points (0 : K s.p) →+ Points A.val) (P : SIDH.Basis (Points A.val) (2 ^ (s.bits + 2))),
      (∀ a, v.inc (f a) = φ (u.inc a)) ∧ P.p = f (Base.restrict B cert.parameters.challenge).p ∧
      P.q = f (Base.restrict B cert.parameters.challenge).q ∧ Key.Issued s A P := by
  intro y
  have valid := (Quat.proposal odd hr x root sign).2
  refine ⟨Quat.index s.p (by omega) valid, Quat.basis s.p (by omega) valid, ?_⟩
  exact key cert period small pos A nz u v ρ _ odd
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    φ onto ker eq (marked_exponent realizes v φ onto eq w π surj comm) bounds.witness

end SQIsign.Deuring
