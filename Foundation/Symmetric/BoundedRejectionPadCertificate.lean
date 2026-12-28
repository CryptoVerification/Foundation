module

public import Foundation.Crypto.Semantics.VectorEncoding
public import Foundation.Machine.CertifiedReduction
public import Foundation.Symmetric.BoundedRejectionPad

/-!
# An observation certificate for bounded rejection sampling

The same observer program receives the same framed requests before
and after the game hop. A separate failure tag makes zero-width success
distinguishable from failure.
-/

@[expose] public section

namespace Foundation.Symmetric.OneTimePad.BoundedRejection
open Machine CryptoLogic Foundation.Probability Machine.BoundedRejectionSampling Filter
open scoped ENNReal


def vectorCode (w : Nat) : FiniteBitEncoding (Bits w) where
  encode := (Foundation.Encoding.vector Bool w).encode
  decode := (Foundation.Encoding.vector Bool w).decode
  decode_encode := (Foundation.Encoding.vector Bool w).roundtrip

theorem vectorCode_length (w : Nat) (x : Bits w) : ((vectorCode w).encode x).length = w :=
  List.length_ofFn

def request (w : Nat) (out : Option (List Bool)) : Unit ⊕ Bits w :=
  match out.bind (vectorCode w).decode with
  | none => .inl ()
  | some x => .inr x

theorem request_success {w : Nat} (x : Bits w) :
    request w (some x.toList) = .inr x := by
  have h : (vectorCode w).decode x.toList = some x := (vectorCode w).decode_encode x
  simp [request, h]

theorem request_failure (w : Nat) : request w none = .inl () := rfl

/-- The domain is restricted to the public width plus the failure case,
so the all-request size obligation is meaningful and provable. -/
def observerInterface (length : Nat → Nat) (challenge : Challenge length) :
    MachineAdversaryInterface (experiment length challenge) where
  Request := fun n _ => Unit ⊕ Bits (length n)
  Response := fun _ _ => Bool
  instanceEncoding := fun n => (vectorCode (length n)).prod (vectorCode (length n))
  requestEncoding := fun n _ => FiniteBitEncoding.unit.sum (vectorCode (length n))
  responseEncoding := fun _ _ => FiniteBitEncoding.bool
  fallback := fun _ _ => false
  assemble := fun n _ response out => response (request (length n) out)

def inputSize (length : Nat → Nat) (challenge : Challenge length)
    (F : InstanceFamily (experiment length challenge)) :
    (observerInterface length challenge).InputSizeBound F where
  limit := fun n => n + 8 * length n + 7
  length_le := by
    intro n x
    rw [MachineAdversaryInterface.machineInput_length]
    change n + 3 + 2 * (((vectorCode (length n)).prod (vectorCode (length n))).encode
        ((F n).1, (F n).2)).length +
      2 * ((FiniteBitEncoding.unit.sum (vectorCode (length n))).encode x).length ≤ _
    cases x <;> simp only [FiniteBitEncoding.prod_encode_length, vectorCode_length,
      FiniteBitEncoding.sum_encode_inl_length, FiniteBitEncoding.sum_encode_inr_length,
      FiniteBitEncoding.unit, List.length_nil] <;> omega

theorem inputSize_polynomial {length : Nat → Nat} (h : PolynomiallyBounded length)
    (challenge : Challenge length) (F : InstanceFamily (experiment length challenge)) :
    PolynomiallyBounded (inputSize length challenge F).limit :=
  (PolynomiallyBounded.id.add ((PolynomiallyBounded.const 8).mul h)).add
    (PolynomiallyBounded.const 7)

noncomputable def source (length r : Nat → Nat) : SecurityObject :=
  SecurityObject.ppt (goal length r) (observerInterface length (fun n => ciphertext (r n)))

noncomputable def target (length : Nat → Nat) : SecurityObject :=
  SecurityObject.ppt (Native.goal length) (observerInterface length (fun _ => Native.ciphertext))

/-- Even before imposing an asymptotic condition on the error, admissibility
is preserved with the identical code, budget and request-size witness. -/
theorem preserves (length r : Nat → Nat) :
    (reduction length r).PreservesAdmissibility
      (source length r).adversaries (target length).adversaries := by
  constructor
  intro F D h
  obtain ⟨p, b, size, hb, halts, hsize, realizes⟩ := h
  exact ⟨p, b, ⟨size.limit, size.length_le⟩, hb, halts, hsize, realizes⟩

/-- Any admitted source observer therefore has a target machine whose budget
is polynomial in the security parameter on every framed request. -/
theorem target_resources (length r : Nat → Nat)
    (F : InstanceFamily (goal length r)) (D : AdversaryFamily (goal length r) F)
    (h : (source length r).adversaries.admissible F D) :
    let J := (target length).interface
    ∃ (p : Program) (q b : Nat → Nat) (size : J.InputSizeBound F),
      J.Realizes F p q D ∧ (source length r).interface.Realizes F p q D ∧
      PolynomiallyBounded q ∧ (∀ input, HaltsWithin p input (q input.length)) ∧
      PolynomiallyBounded size.limit ∧ PolynomiallyBounded b ∧
      ∀ n (x : J.Request n (F n)), HaltsWithin p (J.machineInput n (F n) x) (b n) := by
  obtain ⟨p, q, size, hq, halts, hsize, realizes⟩ := (preserves length r).preserves F D h
  obtain ⟨c, k, hall⟩ := MachineAdversaryInterface.global_monomial_of_polynomiallyBounded hq
  let b := fun n => c * (size.limit n + 1) ^ k
  have hb : PolynomiallyBounded b :=
    (PolynomiallyBounded.const c).mul ((hsize.add (PolynomiallyBounded.const 1)).pow k)
  refine ⟨p, q, b, size, realizes, realizes, hq, halts, hsize, hb, ?_⟩
  intro n x
  exact (halts _).mono ((hall _).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ (size.length_le n x)) k)))

noncomputable def certified (length r : Nat → Nat) (hr : ∀ᶠ n in atTop, n + 1 ≤ r n) :
    CertifiedReduction (source length r) (target length) where
  reduction := reduction length r
  compiler := .identity
  budget := fun p => p.budget
  polynomial := fun p => p.polynomial
  halts := fun p => p.halts
  realizes := fun _ _ _ h => h
  admissibility := preserves length r
  negligible := AdvantageBound.affine_preservesNegligible
    (PolynomiallyBounded.const 1) (error_negligible hr)

theorem secure (length r : Nat → Nat) (hr : ∀ᶠ n in atTop, n + 1 ≤ r n)
    (F : InstanceFamily (goal length r)) : (source length r).Secure F :=
  (certified length r hr).secure F (Native.secure length (target length).adversaries F)

/-- One concrete parameter choice discharges the resource and error
conditions together. The observer interface still charges its own code. -/
theorem linear_security {length : Nat → Nat} (h : PolynomiallyBounded length)
    (F : InstanceFamily (goal length (fun n => n + 1))) :
    PolynomiallyBounded (fun n => budget (input (n + 1) (2 ^ length n : Nat).bits).length
      + (8 * length n + 2)) ∧
    PolynomiallyBounded (inputSize length (fun _ => Native.ciphertext) F).limit ∧
    (source length (fun n => n + 1)).Secure F :=
  ⟨invocation_time h (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)),
    inputSize_polynomial h _ F, secure _ _ (Eventually.of_forall fun _ => le_rfl) F⟩

end Foundation.Symmetric.OneTimePad.BoundedRejection
