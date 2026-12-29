module

public import Foundation.FiatShamir

/-!
# A deliberately easy relation for checking the game boundary

The response echoes the challenge. This tests consistency and freshness,
and makes no hardness claim.
-/

@[expose] public section

namespace FiatShamir.Examples

open Foundation.Probability
open scoped ENNReal
noncomputable section

/-- Commit to a fair bit and echo the challenge. -/
def echo : Sigma where
  Statement := Unit
  Witness := Unit
  Commitment := Bool
  State := Unit
  Challenge := Bool
  Response := Bool
  relation := fun _ _ => True
  generate := PMF.pure ((), ())
  valid := by simp
  commit := fun _ _ => sampleBit.bind fun b => PMF.pure (b, ())
  respond := fun _ c => PMF.pure c
  check := fun _ _ c r => c == r

/-- Transcript acceptance is certain. -/
theorem complete : echo.Complete := by
  intro x w _ t ht
  rw [Sigma.honest, PMF.mem_support_bind_iff] at ht
  obtain ⟨a, _, h⟩ := ht
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨c, _, h⟩ := h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨r, hr, ht⟩ := h
  rw [PMF.mem_support_pure_iff] at ht
  subst t
  have e : (r : Bool) = (c : Bool) := (PMF.mem_support_pure_iff ..).mp hr
  exact beq_iff_eq.mpr e.symm

/-- Example with a target witness type different from the key type. -/
def sound : echo.SpecialSoundness (fun _ (b : Bool) => b = true) where
  extract := fun _ _ _ _ _ _ => some true
  sound := by simp

/-- Supply the commitment through a fresh hint. -/
def sim : echo.Simulator Bool :=
  fun _ a => (uniform Bool).bind fun c => PMF.pure (a, c, c)

/-- The entire observed batch has the real law. -/
theorem exact_batch (q : Nat) :
    echo.simulated (fun _ => sampleBit) sim q = echo.real q := by
  apply echo.simulated_eq
  intro k _
  simp [Sigma.honest, echo, PMF.bind_bind]
  rfl

/-- No restriction on batch observers is needed for this exact simulation. -/
theorem zeroKnowledge :
    HintWHVZK (fun _ => echo) (H := fun _ => Bool) (fun _ _ => sampleBit)
      (fun _ => sim) (fun _ _ => True) := by
  intro q _ D _
  simpa [Sigma.gap, exact_batch] using Negligible.zero

/-- Even a different signature on a previously requested message is excluded. -/
theorem signed_rejected :
    echo.game (fun _ => .sign true fun σ => .submit true (!σ.1, σ.2)) = PMF.pure false := by
  let : Fintype echo.Commitment := inferInstanceAs (Fintype Bool)
  rw [echo.game_eager]
  simp [Sigma.play, Sigma.sign, Query.bind, Query.run, PMF.bind_const]

/-- Reusing a hash answer in a fresh submission succeeds for this insecure protocol. -/
theorem fresh_accepted :
    echo.game (fun _ => .hash (false, true) fun c => .submit true (false, c)) =
      PMF.pure true := by
  let : Fintype echo.Commitment := inferInstanceAs (Fintype Bool)
  rw [echo.game_eager]
  simp [Sigma.play, Sigma.verify, Query.run, echo, PMF.bind_const]

/-- A downstream proof can use the concrete rule for any bounded forger. -/
theorem concrete (A : echo.Statement → echo.Forger Bool) (h q : Nat)
    (bound : ∀ x, echo.Bounded (A x) h q) :
    winProb (echo.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) *
      winProb (echo.hinted (fun _ => sampleBit) sim A h q) +
      q * (((h + q : Nat) : ℝ≥0∞) * 1) := by
  have spread : echo.Spread 1 := fun _ _ _ => eventProb_le_one _ _
  simpa [Sigma.gap, exact_batch] using
    echo.withHints (fun _ => sampleBit) sim A h q bound spread

end
end FiatShamir.Examples
