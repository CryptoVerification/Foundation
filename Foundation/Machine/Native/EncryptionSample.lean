module

public import Foundation.Machine.Native.EncryptionContinuation
public import Foundation.Machine.Rejection.ContinuationDistribution

/-!
# Sampling for native encryption
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Machine.NativeEncryption

/-- The framed request received by the encryption program. -/
def request (n modulus generator q publicKey message : Nat) : List Bool :=
  encodeSecurityParameter n ++ frame (Binary.encode (n + 3) modulus ++
    Binary.encode (n + 3) q ++ Binary.encode (n + 3) generator ++
    Binary.encode (n + 3) publicKey ++ Binary.encode (n + 3) message)

end Machine.NativeEncryption

namespace Machine.NativeEncryptionSample

def tail : Program := ScalarSamplePadding.program.followedBy NativeEncryptionContinuation.program

def program : Program := RejectionContinuation.program tail

def charge (n : Nat) : Nat := 13 * (n + 3) + 19 + NativeEncryptionContinuation.budget n

def encode (n modulus generator publicKey message : Nat) (sample : List Bool) : List Bool :=
  frame (Binary.encode (n + 3) (generator ^ Binary.value sample % modulus)) ++
    frame (Binary.encode (n + 3) (message * (publicKey ^ Binary.value sample % modulus) % modulus))

/-- The consumed request retained to the left of the input head, nearest cell first. -/
def before (n modulus order generator publicKey message : Nat) : List (Option Bool) :=
  (NativeEncryption.request n modulus generator order publicKey message).reverse.map some

private theorem tail_no_randomBit (tape : TapeId) : Instruction.randomBit tape ∉ tail :=
  Program.followedBy_no_randomBit _ _ ScalarSamplePadding.no_randomBit
    NativeEncryptionContinuation.no_randomBit tape

/-- A completed retry branch pads and computes its ciphertext with exactly
the accepted scalar, using the actual saved request and tapes. -/
theorem completion (n modulus order generator publicKey message : Nat) (leading : List Bool)
    (hOne : 1 < modulus) (hModulus : modulus < 2 ^ (n + 3))
    (hGenerator : generator < modulus) (hKey : publicKey < modulus) (hMessage : message < modulus)
    (hLeading : leading ≠ []) (hWidth : (leading ++ [true]).length ≤ n + 3) :
    RejectionContinuation.Completion tail (encode n modulus generator publicKey message) (charge n)
      (before n modulus order generator publicKey message) (n + 3) leading := by
  intro trials accepted member halted
  obtain ⟨sample, hLength, _, hInput, hOutput, hBitsSample⟩ :=
    RejectionSampling.Saved.prepared_halted_layout
      (List.replicate (n + 3) (some true) ++ none::before n modulus order
        generator publicKey message)
      leading hLeading trials accepted member halted
  obtain ⟨padded, a, ha, paddingRun, paddingHalt, retained, _, paddingOutput⟩ :=
    ScalarSamplePadding.runs_saved_layout (before n modulus order generator
      publicKey message) (n + 3)
      (leading ++ [true]) sample hWidth (hLength.le.trans hWidth)
  have paddingEntry : ({inputTape := {left := (leading ++ [true]).reverse.map some ++
      none::(List.replicate (n + 3) (some true) ++ none::before n modulus order generator
            publicKey message)}, outputTape := {left := sample.reverse.map some}} :
        Configuration).Equivalent (accepted.resumeAt 0) :=
    ⟨rfl, rfl, hInput.symm, hOutput.symm⟩
  obtain ⟨actualPadding, actualRun, equivalent⟩ := paddingRun.exists_equivalent paddingEntry
  have actualHalt : actualPadding.halted = true := equivalent.2.1.symm.trans paddingHalt
  have sampleFit : Binary.value sample < 2 ^ (n + 3) :=
    (Binary.value_lt sample).trans_le (Nat.pow_le_pow_right (by omega) (hLength.le.trans hWidth))
  obtain ⟨keyed, b, hb, keyRun, keyHalt, keyBits⟩ := NativeEncryptionContinuation.runs_numbers
    n modulus order generator (Binary.value sample) publicKey message hOne hModulus sampleFit
      hGenerator hKey hMessage
  have keyEntry :
      ({ inputTape :=
           { left := List.replicate (n + 3) (some true) ++
               none :: before n modulus order generator publicKey message },
         outputTape :=
           { left := (Binary.encode (n + 3) (Binary.value sample)).reverse.map some } }
           : Configuration).Equivalent (actualPadding.resumeAt 0) :=
    ⟨rfl, rfl, retained.symm.trans equivalent.2.2.1, paddingOutput.symm.trans equivalent.2.2.2⟩
  obtain ⟨keys, used, bound, run, keyStopped, _, output⟩ :=
    actualRun.followedBy_equivalent keyRun keyEntry
    (Nat.zero_le _) rfl actualHalt keyHalt
  change RunsFor tail (accepted.resumeAt 0) keys used at run
  have limit : used ≤ 13 * (n + 3) + 18 + NativeEncryptionContinuation.budget n := by omega
  obtain ⟨finish, finishHalt, finishBits, evalFinish⟩ :=
    RejectionContinuation.eval_tail run keyStopped tail_no_randomBit limit
  have chargeEq : 13 * (n + 3) + 18 + NativeEncryptionContinuation.budget n + 1 = charge n := by
    unfold charge
    omega
  rw [chargeEq] at evalFinish
  refine ⟨finish, finishHalt, finishBits.trans ?_, evalFinish⟩
  change keys.outputTape.bits = _
  have keyBitsActual : keyed.outputTape.bits =
    encode n modulus generator publicKey message sample := keyBits
  rw [output.bits.symm, keyBitsActual, hBitsSample]

/-- Exact, unrenormalized ciphertext distribution from the saved sampler
and native encryption continuation, including every retry branch. -/
theorem outputMass_nat (n modulus order generator publicKey message : Nat) [NeZero order]
    (hOne : 1 < modulus) (hModulus : modulus < 2 ^ (n + 3)) (hTwo : 2 ≤ order)
    (hOrder : order < 2 ^ (n + 3)) (hGenerator : generator < modulus) (hKey : publicKey < modulus)
      (hMessage : message < modulus) (output : List Bool) :
    outputMassFrom program
      (RejectionSampling.Saved.initial (List.replicate (n + 3) (some true) ++
          none::before n modulus order generator publicKey message) order.bits) output =
      ((Foundation.Probability.uniform (Fin order)).map
        (fun scalar => frame (Binary.encode (n + 3) (generator ^ scalar.val % modulus)) ++
          frame (Binary.encode (n + 3) (message * (publicKey ^ scalar.val % modulus) % modulus))))
            output := by
  obtain ⟨leading, hCanonical⟩ := Binary.nat_bits_canonical order (by omega)
  have hValue : Binary.value (leading ++ [true]) = order := by rw [← hCanonical,
    Binary.value_nat_bits]
  have hLeading : leading ≠ [] := by
    intro empty
    rw [empty] at hValue
    norm_num [Binary.value] at hValue
    omega
  have hLength : order.bits.length ≤ n + 3 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hOrder
  let : Nonempty (Fin (Binary.value (leading ++ [true]))) := ⟨⟨0, by rw [hValue]; omega⟩⟩
  have complete := completion n modulus order generator publicKey message leading
    hOne hModulus hGenerator hKey hMessage hLeading (hCanonical ▸ hLength)
  have law := RejectionContinuation.outputMass_uniform tail
    (encode n modulus generator publicKey message) (charge n)
    (before n modulus order generator publicKey message) (n + 3) leading hLeading complete output
  have encodedLaw : ((Foundation.Probability.uniform (Fin (Binary.value (leading ++ [true])))).map
      (fun scalar => encode n modulus generator publicKey message
          (Binary.encode (leading ++ [true]).length scalar.val))) =
      ((Foundation.Probability.uniform (Fin (Binary.value (leading ++ [true])))).map
        (fun scalar => frame (Binary.encode (n + 3) (generator ^ scalar.val % modulus)) ++
          frame (Binary.encode (n + 3) (message *
                (publicKey ^ scalar.val % modulus) % modulus)))) := by
    congr 1
    funext scalar
    simp only [encode, Binary.value_encode (scalar.isLt.trans
        (Binary.value_lt (leading ++ [true])))]
  rw [encodedLaw] at law
  subst order
  simpa only [program, hCanonical] using law

def expectedBudget (n : Nat) : Nat := 24 * (n + 3) + 24 + charge n

/-- Retry time plus charged padding, both powers, multiplication, scratch erasure,
and framing is bounded in expectation by one explicit polynomial. -/
theorem expectedSteps_nat (n modulus order generator publicKey message : Nat)
    (hOne : 1 < modulus) (hModulus : modulus < 2 ^ (n + 3)) (hTwo : 2 ≤ order)
    (hOrder : order < 2 ^ (n + 3)) (hGenerator : generator < modulus) (hKey : publicKey < modulus)
      (hMessage : message < modulus) :
    expectedStepsFrom program
      (RejectionSampling.Saved.initial (List.replicate (n + 3) (some true) ++ none::before n modulus
          order generator publicKey message) order.bits) ≤ expectedBudget n := by
  obtain ⟨leading, hCanonical⟩ := Binary.nat_bits_canonical order (by omega)
  have hValue : Binary.value (leading ++ [true]) = order := by rw [← hCanonical,
    Binary.value_nat_bits]
  have hLeading : leading ≠ [] := by
    intro empty
    rw [empty] at hValue
    norm_num [Binary.value] at hValue
    omega
  have hLength : order.bits.length ≤ n + 3 := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hOrder
  have complete := completion n modulus order generator publicKey message leading
    hOne hModulus hGenerator hKey hMessage hLeading (hCanonical ▸ hLength)
  simpa only [program, expectedBudget, ← hCanonical] using
    RejectionContinuation.expectedSteps_le tail
      (encode n modulus generator publicKey message) (charge n)
      (before n modulus order generator publicKey message) (n + 3) leading hLeading
        (hCanonical ▸ hLength) complete

theorem expectedBudget_polynomiallyBounded : PolynomiallyBounded expectedBudget :=
  ((((PolynomiallyBounded.const 24).mul (PolynomiallyBounded.id.add
        (PolynomiallyBounded.const 3))).add
    (PolynomiallyBounded.const 24)).add
      ((((PolynomiallyBounded.const 13).mul (PolynomiallyBounded.id.add
            (PolynomiallyBounded.const 3))).add
        (PolynomiallyBounded.const 19)).add
          NativeEncryptionContinuation.budget_polynomiallyBounded))

end Machine.NativeEncryptionSample
