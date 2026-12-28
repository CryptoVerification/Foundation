module

public import Foundation.Machine.Rejection.Approximation
public import Foundation.Machine.Rejection.Resources
public import Foundation.Symmetric.OneTimePad.Native
public import Mathlib.Data.Nat.Size

/-!
# Secrecy of a one-time pad with bounded rejection sampling

Real-or-uniform secrecy for a one-time encryption experiment. The
challenger runs the bounded sampler with modulus 2^w and runs the native
XOR code on success. Framing, key conversion and dispatch are external
experiment operations. Failure is a visible alternative to a ciphertext.
-/

@[expose] public section

namespace Foundation.Symmetric.OneTimePad.BoundedRejection
open Foundation.Probability
open Machine.BoundedRejectionSampling
open scoped ENNReal

theorem width (w : Nat) : (2 ^ w : Nat).bits.length = w + 1 := by
  rw [Nat.size_eq_bits_len, Nat.size_pow]

/-- Extract the low w bits. Every successful candidate is less than 2^w. -/
def key (w : Nat) (raw : List Bool) : Bits w :=
  fun i => (Machine.Binary.encode w (Machine.Binary.value raw))[i.val]'(by simp)

theorem key_list (w : Nat) (raw : List Bool) :
    List.ofFn (key w raw) = Machine.Binary.encode w (Machine.Binary.value raw) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [key]

theorem key_uniform (w : Nat) :
    (exactLaw (2 ^ w : Nat).bits).map (key w) = uniform (Bits w) := by
  rw [uniformLaw, PMF.map_comp]
  refine Eq.trans ?_ (uniform_map_equiv (Machine.Binary.bitsEquiv w).symm)
  apply congrArg (fun f => (uniform (Fin (2 ^ w))).map f)
  funext a
  apply (Machine.Binary.bitsEquiv w).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have h : a.val < 2 ^ (2 ^ w : Nat).bits.length :=
    a.isLt.trans (by simpa using Machine.Binary.value_lt (2 ^ w : Nat).bits)
  rw [Machine.Binary.bitsEquiv_val, Function.comp_apply, key_list,
    Machine.Binary.value_encode h, Machine.Binary.value_encode a.isLt]

noncomputable def encryptNext {w : Nat} (m : Bits w) :
    Option (List Bool) → PMF (Option (List Bool))
  | none => PMF.pure none
  | some raw =>
      Machine.evalWithin Native.encryptionCode
        (Machine.OneTimePad.pairInput (key w raw).toList m.toList) (8 * w + 2)

theorem success {w : Nat} (m : Bits w) (raw : List Bool) :
    encryptNext m (some raw) = PMF.pure (some (encrypt (key w raw) m).toList) :=
  Native.encryption_correct _ _

theorem encryption_halts {w : Nat} (m : Bits w) (raw : List Bool) :
    Machine.HaltsWithin Native.encryptionCode
      (Machine.OneTimePad.pairInput (key w raw).toList m.toList) (8 * w + 2) :=
  Machine.OneTimePad.xor_halts _ _

noncomputable def ciphertext {w : Nat} (r : Nat) (m : Bits w) :
    PMF (Option (List Bool)) :=
  (sample (2 ^ w) r).bind (encryptNext m)

theorem exact_ciphertext {w : Nat} (m : Bits w) :
    ((exactLaw (2 ^ w : Nat).bits).map some).bind (encryptNext m) = Native.ciphertext m := by
  rw [Native.ciphertext_eq_encrypt, ← key_uniform, PMF.map_comp, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext raw
  exact success m raw

theorem failure_mass {w : Nat} (r : Nat) (m : Bits w) :
    ciphertext r m none = sample (2 ^ w) r none := by
  rw [ciphertext, PMF.bind_apply, tsum_eq_single none]
  · simp [encryptNext]
  · intro x hx
    cases x with
    | none => exact (hx rfl).elim
    | some => simp [success]

theorem ciphertext_gap {w : Nat} (r : Nat) (m : Bits w)
    (D : Option (List Bool) → PMF Bool) :
    observerGap (ciphertext r m) (Native.ciphertext m) D ≤ (1/2 : ℝ≥0∞) ^ r := by
  unfold observerGap ciphertext
  rw [← exact_ciphertext, PMF.bind_bind, PMF.bind_bind]
  exact sample_gap (2 ^ w) r (fun raw => (encryptNext m raw).bind D) _

abbrev Challenge (length : Nat → Nat) :=
  ∀ n, Bits (length n) → PMF (Option (List Bool))

/-- The challenge uses the first message. The reference is a freshly
sampled uniform ciphertext by Native.ciphertext_uniform. -/
noncomputable def experiment (length : Nat → Nat) (challenge : Challenge length) : CryptoGoal where
  Instance := fun n => Bits (length n) × Bits (length n)
  Adversary := fun _ _ => Option (List Bool) → PMF Bool
  advantage := fun n messages D => observerGap
    (challenge n messages.1) (Native.ciphertext messages.2) D

noncomputable def goal (length r : Nat → Nat) : CryptoGoal :=
  experiment length (fun n => ciphertext (r n))

theorem advantage_le (length r : Nat → Nat) (n : Nat)
    (I : (goal length r).Instance n) (D : (goal length r).Adversary n I) :
    (goal length r).advantage n I D ≤ (Native.goal length).advantage n I D + error r n := by
  rw [add_comm]
  exact (probabilityGap.triangle _
    (eventProb ((Native.ciphertext I.1).bind D) (· = true)) _).trans
      (add_le_add (ciphertext_gap (r n) I.1 D) (le_refl _))

/-- Identity on messages and on the observer. Only the challenger changes. -/
noncomputable def reduction (length r : Nat → Nat) :
    Reduction (goal length r) (Native.goal length) where
  mapInstance := fun I => I
  reduce := fun _ D => D
  loss := AdvantageBound.affine (fun _ => 1) (error r)
  advantage_le := by
    intro n I D
    simpa only [AdvantageBound.affine, Nat.cast_one, one_mul] using advantage_le length r n I D

theorem bounded (length r : Nat → Nat) : BoundedBy (goal length r) (error r) := by
  intro n I D
  exact (advantage_le length r n I D).trans
    ((add_le_add (Native.advantage_zero length n I D).le (le_refl _)).trans_eq (zero_add _))

/-- A distinguisher for explicit failure attains the actual failure mass. -/
noncomputable def detectsFailure (out : Option (List Bool)) : PMF Bool :=
  PMF.pure out.isNone

theorem detects_failure (length r : Nat → Nat) (n : Nat) (I : (goal length r).Instance n) :
    (goal length r).advantage n I detectsFailure = sample (2 ^ length n) (r n) none := by
  have detect (p : PMF (Option (List Bool))) :
      eventProb (p.bind detectsFailure) (· = true) = p none := by
    change eventProb (p.map Option.isNone) _ = _
    rw [eventProb_map]
    simp
    exact PMF.toOuterMeasure_apply_singleton p none
  change probabilityGap (eventProb ((ciphertext (r n) I.1).bind detectsFailure) (· = true))
    (eventProb ((Native.ciphertext I.2).bind detectsFailure) (· = true)) = _
  rw [detect, detect, failure_mass, Native.ciphertext_uniform]
  simp [probabilityGap, PMF.map_apply]

/-- Time charged to the two native invocations, using the full serialized
sampler input. The challenger may skip the second invocation on failure. -/
theorem invocation_time {length r : Nat → Nat} (h : PolynomiallyBounded length)
    (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun n => budget (input (r n) (2 ^ length n : Nat).bits).length
      + (8 * length n + 2)) := by
  have hw : PolynomiallyBounded (fun n => (2 ^ length n : Nat).bits.length) := by
    simp only [width]
    exact h.add (PolynomiallyBounded.const 1)
  exact (time_polynomial hw hr).add (Native.profile_time_polynomial h).2

end Foundation.Symmetric.OneTimePad.BoundedRejection
