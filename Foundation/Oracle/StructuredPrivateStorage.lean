module

public import Foundation.Oracle.PrivateEncodedStorage
public import Foundation.Oracle.StructuredCodeFamilies

/-!
# Structural storage bounds for private callers

Keep the private caller and both native programs with the full
initialization runtime. The storage bound uses structural encodings
for each program and includes the saved caller and its trace.
-/

@[expose] public section

namespace CryptoOracle.Interactive.StructuredPrivateStorage

open Machine Foundation.Probability StructuredCodeStorage
open PrivateControllerEncoding (initializationRuntime runtime initializationMaxPc)
universe u
variable {State : Type u}

def completeEncoding (E : FiniteBitEncoding State) :=
  Machine.StructuredCodeEncoding.program.prod (Machine.StructuredCodeEncoding.program.prod
    (codeEncoding.prod (initializationRuntime E)))

def codeBits (generator native : Machine.Program) (code : Code) : Nat :=
  2 * (Machine.StructuredCodeEncoding.program.encode generator).length +
  2 * (Machine.StructuredCodeEncoding.program.encode native).length +
  2 * (codeEncoding.encode code).length + 3

theorem codeBits_le (generator native : Machine.Program) (code : Code) :
    codeBits generator native code ≤
      20 * (generator.addressCap + native.addressCap + EncodedStorage.addressCap code) +
      96 * (generator.length + native.length) + 108 * code.length + 9 := by
  have hg := Machine.StructuredCodeEncoding.program_length_le generator
  have hn := Machine.StructuredCodeEncoding.program_length_le native
  have hc := code_length code
  unfold codeBits
  omega

theorem complete_length (E : FiniteBitEncoding State) (generator native : Machine.Program)
    (code : Code) (caller : Configuration State) (c : OneUseInitialization.Control State) :
    ((completeEncoding E).encode (generator, native, code, runtime caller c)).length =
      codeBits generator native code + ((initializationRuntime E).encode
        (runtime caller c)).length := by
  simp only [completeEncoding, FiniteBitEncoding.prod_encode_length, codeBits]
  omega

def bound (generator native : Machine.Program) (code : Code)
    (initialAddress initialExtent horizon stateIncrement responseCap : Nat) : Nat :=
  let address := initialAddress + horizon *
    (generator.addressCap + native.addressCap + EncodedStorage.addressCap code + 1)
  let extent := initialExtent + horizon * (stateIncrement + responseCap + 2)
  codeBits generator native code + 32 * address +
    144 * (4 * extent ^ 2 + 11 * extent + 2) + 16 * extent + 256

/-- Transfer the established runtime bound by cancelling the old code
contribution and charging exactly the new three framed blocks. -/
theorem peak (E : FiniteBitEncoding State) (stateSize : State → Nat)
    (hState : ∀ state, (E.encode state).length ≤ stateSize state)
    (generator native : Machine.Program) (code : Code) (oracle : BitOracle State)
    (caller : Configuration State) (stateIncrement responseCap : Nat)
    (hOracle : ∀ state request result, result ∈ (oracle state request).support →
      stateSize result.1 ≤ stateSize state + stateIncrement ∧ result.2.length ≤ responseCap)
    (horizon elapsed : Nat) (he : elapsed ≤ horizon)
    (start target : OneUseInitialization.Control State)
    (ht : target ∈ (TimedExecution.eval
      (OneUseInitialization.step generator native code oracle caller) elapsed start).support) :
    ((completeEncoding E).encode (generator, native, code, runtime caller target)).length ≤
      bound generator native code (initializationMaxPc caller start)
        (ControllerExtent.initializationExtent stateSize caller start)
        horizon stateIncrement responseCap := by
  have h := PrivateControllerEncoding.encoded_peak E stateSize hState generator native code
    oracle caller stateIncrement responseCap hOracle horizon elapsed he start target ht
  rw [PrivateControllerEncoding.complete_length] at h
  rw [complete_length]
  dsimp only [PrivateControllerEncoding.encodedBound] at h
  dsimp only [bound]
  omega

theorem bound_family {generator native : Nat → Machine.Program} {code : Nat → Code}
    (hg : PolynomialProgram generator) (hn : PolynomialProgram native) (hc : PolynomialCode code)
    {initialAddress initialExtent horizon stateIncrement responseCap : Nat → Nat}
    (hAddress : PolynomiallyBounded initialAddress) (hExtent : PolynomiallyBounded initialExtent)
    (hTime : PolynomiallyBounded horizon) (hIncrement : PolynomiallyBounded stateIncrement)
    (hResponse : PolynomiallyBounded responseCap) :
    PolynomiallyBounded (fun n => bound (generator n) (native n) (code n)
      (initialAddress n) (initialExtent n) (horizon n) (stateIncrement n) (responseCap n)) := by
  have blocks := ((((PolynomiallyBounded.const 2).mul hg.encoded).add
    ((PolynomiallyBounded.const 2).mul hn.encoded)).add
    ((PolynomiallyBounded.const 2).mul hc.encoded)).add (PolynomiallyBounded.const 3)
  have addresses := ((hg.addresses.add hn.addresses).add hc.addresses).add
    (PolynomiallyBounded.const 1)
  have ha := hAddress.add (hTime.mul addresses)
  have he := hExtent.add (hTime.mul ((hIncrement.add hResponse).add (PolynomiallyBounded.const 2)))
  have hq := (((PolynomiallyBounded.const 4).mul (he.pow 2)).add
    ((PolynomiallyBounded.const 11).mul he)).add (PolynomiallyBounded.const 2)
  exact ((((blocks.add ((PolynomiallyBounded.const 32).mul ha)).add
    ((PolynomiallyBounded.const 144).mul hq)).add
      ((PolynomiallyBounded.const 16).mul he)).add (PolynomiallyBounded.const 256))

end CryptoOracle.Interactive.StructuredPrivateStorage
