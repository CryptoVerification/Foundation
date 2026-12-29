module

public import Foundation.UC.Activation.Experiment
public import Mathlib.Logic.Encodable.Basic

/-!
# A boundary of uniform implementation

A semantic family is an arbitrary function of the parameter. Even a fixed one-bit observer
can separate some such family from every program in any one countably coded execution model.
This concerns uniform translation of all families, not the expressiveness of efficient ones.
-/

@[expose] public section

namespace UC.Activation

open Foundation.Probability Filter
open scoped ENNReal

/-- Only one request is needed for the separation. -/
abbrev output : Port := ⟨Unit, fun _ => Bool⟩

/-- Send a single public request and return the answer. -/
def read : Environment output output := .ask (.inl ()) .done

/-- A single public bit with an inert adversarial interface. -/
noncomputable def signal (b : Bool) : World output output where
  State := Unit
  init := PMF.pure ()
  honest _ _ := PMF.pure (b, ())
  adversary _ _ := PMF.pure (false, ())

theorem read_signal (b : Bool) : (signal b).exec read = PMF.pure b := by
  unfold World.exec
  erw [show (signal b).init = PMF.pure () from rfl, PMF.pure_bind]
  change ((PMF.pure (b, ())).bind (fun r => PMF.pure (r.1, r.2))).map Prod.fst = _
  rw [PMF.pure_bind, PMF.pure_map]

private theorem far (x : ℝ≥0∞) :
    (2 : ℝ≥0∞)⁻¹ ≤ probabilityGap
      (winProb (PMF.pure (decide (x ≤ (2 : ℝ≥0∞)⁻¹)))) x := by
  have half : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel] <;> simp
  by_cases h : x ≤ (2 : ℝ≥0∞)⁻¹
  · simp only [decide_eq_true h, winProb_true, probabilityGap]
    apply le_sup_of_le_left
    apply ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (by simp) h)
    exact ((add_le_add le_rfl h).trans half.le)
  · simp only [decide_eq_false h, winProb_false, probabilityGap, tsub_zero]
    exact le_sup_of_le_right (le_of_not_ge h)

/-- For every uniform finite-code backend there is a semantic family it cannot approximate
even up to negligible error. Each code is revisited at arbitrarily large parameters. -/
theorem no_uniform_translation {C : Type} [Encodable C] (run : C → Nat → PMF Bool) :
    ∃ R : Family (fun _ => output) (fun _ => output), ∀ code : C,
      ¬ Negligible (fun n => probabilityGap ((R n).accept read) (winProb (run code n))) := by
  let bit := fun (c : C) (n : Nat) => decide (winProb (run c n) ≤ (2 : ℝ≥0∞)⁻¹)
  let R := fun n => signal (((Encodable.decode (α := C) (Nat.unpair n).1).map
    (fun c => bit c n)).getD false)
  refine ⟨R, fun c h => ?_⟩
  obtain ⟨m, hm⟩ := eventually_atTop.1 (h 0)
  let n := Nat.pair (Encodable.encode c) (m + 2)
  have hn : m + 2 ≤ n := Nat.right_le_pair _ _
  have bound := hm n (by omega)
  have e : R n = signal (bit c n) := by
    simp [R, n, Encodable.encodek]
  dsimp only at bound
  rw [e, World.accept, read_signal] at bound
  have small : invPoly 1 n < (2 : ℝ≥0∞)⁻¹ := by
    rw [invPoly, pow_one, ENNReal.inv_lt_inv]
    exact_mod_cast (show 2 < n + 1 by omega)
  exact (not_lt_of_ge (far _)) (lt_of_le_of_lt bound small)

end UC.Activation
