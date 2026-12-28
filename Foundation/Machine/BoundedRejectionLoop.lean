module

public import Foundation.Machine.BoundedRejectionTrial

/-!
# Counter and erasure loops for bounded rejection sampling

The counter and erasure loops are part of the running code. The resulting
law keeps every success at its original mass and sends exhaustion to [].
-/

@[expose] public section

namespace Machine.BoundedRejectionSampling
open Foundation.Probability

set_option maxRecDepth 6000

private def erasing (before : List (Option Bool)) (left : List Bool)
    (current : Option Bool) (right : List (Option Bool)) (sample : List Bool) (k : Nat) :
    Configuration :=
  { pc := 49
    inputTape := { left := left.map some ++ none::before, current := current, right := right }
    outputTape := { left := sample.map some, right := List.replicate k none } }

private theorem erase_all (before : List (Option Bool)) (left : List Bool)
    (current : Option Bool) (right : List (Option Bool)) (sample : List Bool) (k : Nat)
    (length : sample.length = left.length) :
    evalConfigWithin program (erasing before left current right sample k) (5 * left.length + 2) =
      PMF.pure ({ pc := 12
                  inputTape := { left := before, right :=
                    left.reverse.map some ++ current :: right }
                  outputTape := blanks (k + left.length) } : Configuration) := by
  induction left generalizing current right sample k with
  | nil =>
    have : sample = [] := List.eq_nil_of_length_eq_zero length
    subst sample
    apply checked
    rfl
  | cons b rest ih =>
    cases sample with
    | nil => simp at length
    | cons c tail =>
      have h : trace 5 (erasing before (b::rest) current right (c::tail) k) =
          some (erasing before rest (some b) (current::right) tail (k + 1)) := by
        cases b <;> rfl
      rw [show 5 * (b::rest).length + 2 = 5 + (5 * rest.length + 2) by simp; omega,
        evalConfigWithin_add, checked h, PMF.pure_bind, ih _ _ _ _ (by simpa using length)]
      simp [List.reverse_cons, show k + 1 + rest.length = k + (rest.length + 1) by omega]

theorem finish_law (s r : Nat) (bits sample : List Bool)
    (hl : sample.length = bits.length) (k : Nat) :
    run (finish s r bits sample) (5 * bits.length + 3 + k) =
      if Binary.value sample < Binary.value bits then PMF.pure (some sample)
      else run (counter s r bits bits.length) k := by
  split
  next hit =>
    have h : trace 2 (finish s r bits sample) =
        some { (finish s r bits sample) with pc := 48, halted := true } := by
      simp only [finish, hit, if_true]
      rfl
    rw [show 5 * bits.length + 3 + k = 2 + (5 * bits.length + 1 + k) by omega,
      run_trace h, run_halted _ rfl]
    simp [finish, Configuration.outputBits, Tape.bits]
  next miss =>
    have h : trace 1 (finish s r bits sample) = some
        (erasing (marks s ++ tokens r) bits.reverse none [] sample.reverse 0) := by
      simp only [finish, miss, if_false]
      split <;> rfl
    rw [show 5 * bits.length + 3 + k = 1 + ((5 * bits.reverse.length + 2) + k) by simp; omega,
      run_trace h, run_add, erase_all _ _ _ _ _ _ (by simpa using hl), PMF.pure_bind]
    simp [counter, suffix]

/-- A common per-attempt allowance and a last scan of the spent tokens. -/
def loopBudget (width spent remaining : Nat) : Nat :=
  remaining * (4 * (spent + remaining) + 12 * width + 13) + (2 * (spent + remaining) + 3)

theorem loopBudget_step (w s r : Nat) :
    4 * s + 5 + (5 + 7 * w) + (5 * w + 3) + loopBudget w (s + 1) r ≤ loopBudget w s (r + 1) := by
  unfold loopBudget
  rw [show s + (r + 1) = s + 1 + r by omega, Nat.add_mul r 1, Nat.one_mul]
  omega

/-- Outer none denotes evaluator timeout. Inner failure is a halted empty output. -/
def encodeResult (out : Option (List Bool)) : Option (List Bool) := some (out.getD [])

theorem loop (bits : List Bool) (hw : 2 ≤ bits.length) (r s old n : Nat)
    (ho : old ≤ bits.length) (hn : loopBudget bits.length s r ≤ n) :
    run (counter s r bits old) n =
      (RejectionSampling.trialWeights bits r).map encodeResult := by
  induction r generalizing s old n with
  | zero =>
    have he : 2 * s + 3 ≤ n := by simpa [loopBudget] using hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [exhausted, RejectionSampling.trialWeights, PMF.pure_map]
    rfl
  | succ r ih =>
    have h := (loopBudget_step bits.length s r).trans hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
      (show 4 * s + 5 + (5 + 7 * bits.length) + (5 * bits.length + 3) ≤ n by omega)
    have hr : loopBudget bits.length (s + 1) r ≤ k := by omega
    rw [hk, Nat.add_assoc _ (5 * bits.length + 3), Nat.add_assoc _ (5 + 7 * bits.length),
      run_add, consume, PMF.pure_bind, run_add, draw_candidate _ _ bits old hw ho,
      PMF.bind_map, RejectionSampling.trialWeights, RejectionSampling.candidateTrial,
      PMF.bind_map, PMF.map_bind]
    congr 1
    funext b
    simp only [Function.comp_def, finish_law _ _ bits (List.ofFn b) (by simp),
      ih (s + 1) bits.length k (Nat.le_refl _) hr]
    split_ifs <;> simp [PMF.pure_map, encodeResult]

end Machine.BoundedRejectionSampling
