module

public import Foundation.Symmetric.SecretPrefixMAC.Physical

/-!
# From categorical actions to operational MAC security

From the categorical code action to the observed success probabilities.
The source is the real public game. The target is the physical device that
retains raw rows throughout the complete interaction. No machine realization
hypothesis is required for the target.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Probability
open scoped ENNReal
set_option maxHeartbeats 800000

variable {s : Settings} (p : Profile s)

/-- Success of the supplied code in the constructed public world. -/
noncomputable def publicSuccess (code : Code) (i : Nat) : ℝ≥0∞ :=
  eventProb (Source.game (Foundation.Hash.realWorld (s.initial i) (s.terminal i))
    [] (s.messageLimit i) code (input i) (p.fuel i)) (· = true)

/-- Success after running the loaded ROM client and checking its actual
submission with the final challenger state. -/
noncomputable def deviceSuccess (image : Code) (i : Nat) : ℝ≥0∞ :=
  eventProb ((Physical.checked (κ := s.κ i) (n := s.n i)
    (s.initial i).toList (s.terminal i).toList image (input i) (p.fuel i)).map
      (wins (s.messageLimit i) ∘ Prod.snd)) (· = true)

variable {A : AdversaryFamily (source s) family} (W : (sourceRuntime p).Witness family A)

theorem publicSuccess_eq :
    publicSuccess p W.code = advantageProfile (source s) family A := by
  funext i
  exact congrArg (fun law => eventProb law (· = true)) (W.realizes.2 i)

theorem deviceSuccess_eq :
    deviceSuccess p (link .simulate W.code) =
      advantageProfile (target s) family (fun i => merge s i (A i)) := by
  funext i
  exact congrArg (fun law => eventProb law (· = true)) (Physical.emitted_game p W i)

/-- Pointwise statement: no growth or negligibility premise. -/
theorem physical_gap (i : Nat) :
    probabilityGap (publicSuccess p W.code i) (deviceSuccess p (link .simulate W.code) i)
      ≤ error s i ∧ deviceSuccess p (link .simulate W.code) i ≤ romBound s i := by
  rw [publicSuccess_eq p W, deviceSuccess_eq p W]
  exact ⟨advantage_gap s i (A i), rom_bounded s _ trivial i⟩

theorem physical_bound (i : Nat) :
    publicSuccess p W.code i ≤ romBound s i + error s i := by
  have ⟨gap, h⟩ := physical_gap p W i
  rw [add_comm]
  exact le_trans (tsub_le_iff_right.mp ((le_max_left _ _).trans gap)) (add_le_add le_rfl h)

/-- The context morphism emits the very image used in the comparison.
All numerical guarantees refer to these two particular programs. -/
theorem end_to_end (g : Growth s) (hk : ∀ᶠ i in Filter.atTop, i ≤ s.κ i) :
    let image := ((wholeReduction p).mapWitness family A W).code
    (Crypto.programs Logic.parameters).map Logic.proof.arrow.op
      ⟨(0 : Fin 1), W.code⟩ = [⟨(0 : Fin 1), image⟩] ∧
    encoded image = encoded W.code + 26 ∧
    PolynomiallyBounded (inputLength s) ∧ PolynomiallyBounded (queries s) ∧
    PolynomiallyBounded (duration p) ∧ PolynomiallyBounded (storage p image) ∧
    (∀ i, MeasuredWithin p image i) ∧
    (∀ i, probabilityGap (publicSuccess p W.code i) (deviceSuccess p image i) ≤ error s i ∧
      deviceSuccess p image i ≤ romBound s i) ∧
    (∀ i, publicSuccess p W.code i ≤ romBound s i + error s i) ∧
    Negligible (publicSuccess p W.code) := by
  obtain ⟨hsize, hi, hq, ht, hs, hm⟩ := resources p g W
  refine ⟨Logic.programs_run W.code, hsize, hi, hq, ht, hs, hm, physical_gap p W,
    physical_bound p W, ?_⟩
  rw [publicSuccess_eq p W]
  exact certified_secure p g hk A W.admissible

end Foundation.Symmetric.SecretPrefixMAC.Whole
