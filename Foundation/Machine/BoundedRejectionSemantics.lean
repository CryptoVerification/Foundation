module

public import Foundation.Machine.BoundedRejectionLoop
public import Foundation.Machine.StructuredCodeEncoding

/-!
# Time and storage bounds for bounded rejection sampling

Uniform time and storage bounds on the single finite program, including
all malformed raw inputs. The inner failure case is a halted empty tape.
The outer failure case of evalWithin would be an evaluator timeout.
-/

@[expose] public section

namespace Machine.BoundedRejectionSampling

open Foundation.Probability
set_option maxRecDepth 6000

/-- A quadratic bound in the complete input length, including the counter. -/
def budget (n : Nat) : Nat := 16 * n + 16 + n * (16 * n + 16)

theorem budget_polynomial : PolynomiallyBounded budget := by
  have a := ((PolynomiallyBounded.const 16).mul PolynomiallyBounded.id).add
    (PolynomiallyBounded.const 16)
  exact a.add (PolynomiallyBounded.id.mul a)

theorem enough (r w : Nat) :
    3 * r + 5 * w + 6 + loopBudget w 0 r ≤ budget (r + w + 1) := by
  unfold budget loopBudget
  have h := Nat.mul_le_mul (show r ≤ r + w + 1 by omega)
    (show 4 * (0 + r) + 12 * w + 13 ≤ 16 * (r + w + 1) + 16 by omega)
  omega

/-- The specification for a canonical positive modulus preserves the
failure mass. A nonzero allowance for modulus one uses no random bits. -/
noncomputable def outcomes (r : Nat) (bits : List Bool) : PMF (Option (List Bool)) :=
  if bits = [true] ∧ r ≠ 0 then PMF.pure (some [false])
  else RejectionSampling.trialWeights bits r

theorem zero_trials (bits : List Bool) : outcomes 0 bits = PMF.pure none := by
  simp [outcomes, RejectionSampling.trialWeights]

theorem modulus_one (r : Nat) : outcomes (r + 1) [true] = PMF.pure (some [false]) := by
  simp [outcomes]

theorem eval_valid (r : Nat) (leading : List Bool) :
    let bits := leading ++ [true]
    evalWithin program (input r bits) (budget (input r bits).length) =
      (outcomes r bits).map encodeResult := by
  intro bits
  have h : 3 * r + 5 * bits.length + 6 + loopBudget bits.length 0 r ≤
      budget (input r bits).length := by rw [input_length]; exact enough r bits.length
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  change run (Configuration.initial (input r bits)) _ = _
  rw [hk, Nat.add_assoc _ _ k, run_add, prepare_valid r leading, PMF.pure_bind]
  dsimp only [bits]
  cases leading with
  | nil =>
    rw [List.nil_append]
    cases r with
    | zero =>
      rw [zero_trials, PMF.pure_map]
      exact exhausted 0 [true] 0 k
    | succ r =>
      rw [modulus_one, PMF.pure_map]
      have he : 10 ≤ loopBudget ([true] : List Bool).length 0 (r + 1) + k := by
        have t := loopBudget_step 1 0 r
        change 10 ≤ loopBudget 1 0 (r + 1) + k
        omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le he
      rw [hm]
      exact one r m
  | cons b rest =>
    have hw : 2 ≤ ((b::rest) ++ [true]).length := by simp
    have ne : (b::rest) ++ [true] ≠ [true] := by
      intro eq
      rw [eq] at hw
      simp at hw
    simp only [outcomes, ne, false_and, if_false]
    exact loop _ hw _ _ _ _ (Nat.zero_le _) (Nat.le_add_right _ _)

theorem eval_invalid (r : Nat) (bits : List Bool)
    (bad : bits = [] ∨ ∃ leading, bits = leading ++ [false]) :
    evalWithin program (input r bits) (budget (input r bits).length) = PMF.pure (some []) := by
  have h : 3 * r + 3 + 3 * bits.length + 4 ≤ budget (input r bits).length := by
    rw [input_length]
    unfold budget
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk]
  exact invalid_modulus r bits bad k

theorem eval_missing (r : Nat) :
    evalWithin program (List.replicate r true) (budget (List.replicate r true).length) =
      PMF.pure (some []) := by
  have h : 3 * r + 2 ≤ budget (List.replicate r true).length := by
    rw [List.length_replicate]
    unfold budget
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk]
  exact missing_separator r k

theorem input_cases (raw : List Bool) :
    (∃ r, raw = List.replicate r true) ∨ ∃ r bits, raw = input r bits := by
  induction raw with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons b l ih =>
    cases b with
    | false => exact Or.inr ⟨0, l, rfl⟩
    | true =>
      rcases ih with ⟨r, rfl⟩ | ⟨r, bits, rfl⟩
      · exact Or.inl ⟨r + 1, rfl⟩
      · exact Or.inr ⟨r + 1, bits, rfl⟩

theorem modulus_cases (bits : List Bool) :
    (bits = [] ∨ ∃ leading, bits = leading ++ [false]) ∨ ∃ leading, bits = leading ++ [true] := by
  cases e : bits.reverse with
  | nil => exact Or.inl (Or.inl (by simpa using congrArg List.reverse e))
  | cons b t =>
    have h : bits = t.reverse ++ [b] := by simpa using congrArg List.reverse e
    cases b with
    | false => exact Or.inl (Or.inr ⟨_, h⟩)
    | true => exact Or.inr ⟨_, h⟩

/-- Every operational branch halts, including on arbitrary unframed inputs. -/
theorem halts (raw : List Bool) : HaltsWithin program raw (budget raw.length) := by
  apply haltsWithin_of_no_timeout_support
  rcases input_cases raw with ⟨r, rfl⟩ | ⟨r, bits, rfl⟩
  · rw [eval_missing]
    simp
  rcases modulus_cases bits with bad | ⟨leading, rfl⟩
  · rw [eval_invalid r bits bad]
    simp
  rw [eval_valid]
  intro h
  obtain ⟨x, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  cases he

theorem polynomialTime : PolynomialTime program := ⟨budget, budget_polynomial, halts⟩

/-- Charge the encoded program, control state and both represented tapes. -/
def storage (n : Nat) : Nat := StructuredCodeEncoding.bound program 0 (n + 2) (budget n)

theorem storage_polynomial : PolynomiallyBounded storage :=
  StructuredCodeEncoding.bound_polynomial program PolynomiallyBounded.zero
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 2)) budget_polynomial

theorem peak (raw : List Bool) (elapsed : Nat) (he : elapsed ≤ budget raw.length)
    (c : Configuration)
    (hc : c ∈ (evalConfigWithin program (Configuration.initial raw) elapsed).support) :
    (StructuredCodeEncoding.completeEncoding.encode (program, c)).length ≤ storage raw.length := by
  rw [← timed_eval_eq] at hc
  apply (StructuredCodeEncoding.peak program _ _ he _ c hc).trans
  have h : (Configuration.initial raw).tapeCells ≤ raw.length + 2 :=
    Nat.add_le_add_right (Tape.cells_ofBits_le raw) 1
  exact StructuredCodeEncoding.bound_mono program (Nat.le_refl 0) h (Nat.le_refl _)

end Machine.BoundedRejectionSampling
