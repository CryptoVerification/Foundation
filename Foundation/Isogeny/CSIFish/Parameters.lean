module

public import Foundation.Isogeny.CSIFish.Cyclic
public import Foundation.Isogeny.CSIFish.MerkleSecurity

/-!
# The public CSIDH-512 order used for CSI-FiSh

The value N is an input to the formalization. The order certificate below
refers to the actual class of the degree-three ideal in the CSIDH order.
Its numerical value alone does not prove this certificate.
-/

@[expose] public section

namespace CSIFish.Level512

open Foundation.Probability FiatShamir
open scoped ENNReal
noncomputable section

/-- Published class number for the conductor-two order. -/
def N : ℕ :=
  3 * 37 * 1407181 * 51593604295295867744293584889 *
    31599414504681995853008278745587832204909

theorem size : 2 ^ 257 < N ∧ N < 2 ^ 258 ∧ N % 2 = 1 := by decide +kernel

instance : NeZero N := ⟨by decide +kernel⟩

/-- The same certified characteristic, degree list and order as CSIDH-512. -/
abbrev D := CSIDH.Level512.params

/-- The degree-three split prime is first. -/
def first : Fin D.degrees.length := ⟨0, by decide +kernel⟩

theorem degree : D.degrees.get first = 3 := rfl

variable [MulAction D.Group D.Curve]

/-- Curve and class group hypotheses for this specific parameter set. -/
structure Certificate : Prop where
  /-- The order of the class of (3, π − 1). -/
  order : orderOf (D.generators first) = N
  /-- The action is free on the distinguished Montgomery curve. -/
  free : Function.Injective (fun g : D.Group => g • D.base)
  /-- One-step twist law at degree three. -/
  reverse : ∀ x : D.Curve, D.twist (D.generators first • x) =
    CSIDH.backward (D.odd first) (D.factor first) • D.twist x

variable (C : Certificate)

/-- Scalar presentation certified by the degree-three ideal. -/
def cyclic : Cyclic D N := ⟨first, C.order, C.free, C.reverse⟩

/-- A public tuple with 2^d entries supports both signature formats. -/
def suite (d t : ℕ) := (cyclic C).suite (2 ^ d) t

/-- The scalar domain for each nonce has the published cardinality. -/
theorem card (d t : ℕ) : Fintype.card (suite C d t).G = N := ZMod.card N

/-- Signed challenge cardinality counts the base only once. -/
theorem error (d t : ℕ) : (suite C d t).protocol.knowledgeError =
    (((2 ^ d * 2 + 1) ^ t : ℕ) : ℝ≥0∞)⁻¹ :=
  (suite C d t).challenge_error

/-- Honest signing and verification on curve coefficients for a fixed hash. -/
theorem sign_correct (d t : ℕ) (a : Fin (2 ^ d) → ZMod N) {M : Type} (m : M)
    (H : (Fin t → D.Curve) × M → (suite C d t).Challenge) :
    (((suite C d t).sign a m >>= (suite C d t).verify ((suite C d t).publish a) m).run H) =
      PMF.pure true :=
  (suite C d t).sign_correct a m H

/-- Concrete query-dependent security inequality on the validated curve domain. -/
theorem bound (d t : ℕ) {M : Type}
    (A : (suite C d t).Key → (suite C d t).Attack M) (h q : ℕ) {η : ℝ≥0∞}
    (budget : ∀ x, (suite C d t).Bounded (A x) h q)
    (hard : (suite C d t).advantage ((suite C d t).reduction A h q) +
      (((2 ^ d * 2 + 1) ^ t : ℕ) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb ((suite C d t).game A) ≤ ((h + 1 : ℕ) : ℝ≥0∞) * η +
      q * (((h + q : ℕ) : ℝ≥0∞) * ((N ^ t : ℕ) : ℝ≥0∞)⁻¹) := by
  rw [← card C d t]
  exact (suite C d t).bound _ _ _ budget hard

/-- Full binary trees require exactly 2^d unique leaf addresses. -/
def tree (d t : ℕ) {Seed Digest : Type} (seed : PMF Seed)
    (H : Seed → Merkle.Node D.Curve Digest → Digest) : Merkle.Config (suite C d t) where
  depth := d
  address := (Fintype.equivFinOfCardEq (show Fintype.card (Merkle.Address d) = 2 ^ d from
    by simp [Merkle.Address])).symm
  Seed := Seed
  Digest := Digest
  seed := seed
  hash := H

end
end CSIFish.Level512
