module

public import Foundation.Isogeny.CSIFish.Protocol

/-!
# Exact transcript simulation and commitment entropy
-/

@[expose] public section

namespace CSIFish.Suite

open Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

variable (P : Suite)

/-- Challenge and response are both uniform. Commitments follow by public recovery. -/
def simulate (x : P.Key) : PMF P.protocol.Transcript :=
  (uniform P.Challenge).bind fun c => (uniform P.Scalars).map fun r =>
    (P.recover x (r, c), c, r, c)

/-- At each fixed challenge the response is a translation of uniform coins. -/
theorem uniform_response (a : P.Secret) (c : P.Challenge) :
    (uniform P.Scalars).map (fun b => P.respond a b c) = uniform P.Scalars := by
  let e : P.Scalars ≃ P.Scalars :=
    { toFun := fun b => P.respond a b c
      invFun := fun r i => r i + P.scalar a (c i)
      left_inv := by intro b; funext i; exact sub_add_cancel _ _
      right_inv := by intro r; funext i; exact add_sub_cancel_right _ _ }
  exact uniform_map_equiv e

/-- Perfect honest-verifier zero knowledge at each generated key. -/
theorem simulation (a : P.Secret) :
    P.simulate (P.publish a) = P.protocol.honest (P.publish a) a := by
  unfold simulate
  change _ = (P.commit a).bind fun z => (uniform P.Challenge).bind fun c =>
    (PMF.pure (P.respond z.2.1 z.2.2 c, c)).bind fun σ => PMF.pure (z.1, c, σ)
  simp only [commit, PMF.bind_map, Function.comp_def, PMF.pure_bind]
  rw [PMF.bind_comm (uniform P.Scalars)]
  apply congrArg (PMF.bind _)
  funext c
  conv_lhs => rw [← P.uniform_response a c]
  simp only [PMF.map_comp, Function.comp_def, P.correct]
  rfl

theorem complete : P.protocol.Complete := by
  intro x a h t ht
  change P.publish a = x at h
  subst x
  erw [← P.simulation a] at ht
  obtain ⟨c, _, hc⟩ := (PMF.mem_support_bind_iff ..).mp ht
  obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hc
  exact decide_eq_true ⟨rfl, rfl⟩

/-- Exact simulation extends to arbitrary batches under one and the same key. -/
theorem batch (q : Nat) :
    P.protocol.simulated (fun _ => PMF.pure ()) (fun x _ => P.simulate x) q =
      P.protocol.real q := by
  apply FiatShamir.Sigma.simulated_eq
  intro k hk
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hk
  rw [PMF.pure_bind]
  exact P.simulation a

/-- Exact cardinality of the repeated signed alphabet. -/
theorem challenge_error :
    P.protocol.knowledgeError = (((P.keys * 2 + 1) ^ P.rounds : Nat) : ℝ≥0∞)⁻¹ := by
  change (Fintype.card P.Challenge : ℝ≥0∞)⁻¹ = _
  simp [Challenge, Index]

/-- Maximum point mass of the commitment vector. -/
theorem spread : P.protocol.Spread (((Fintype.card P.G ^ P.rounds : Nat) : ℝ≥0∞)⁻¹) := by
  intro (k : P.Key × P.Secret) _ (u : P.Commitment)
  change eventProb (P.commit k.2) (·.1 = u) ≤ _
  unfold commit
  rw [eventProb_map]
  by_cases h : ∃ b, P.ephemeral b = u
  · obtain ⟨b, rfl⟩ := h
    simp only [P.injective.eq_iff, uniform_guess]
    simp [Scalars]
  · push Not at h
    simp [eventProb, h]

end
end CSIFish.Suite
