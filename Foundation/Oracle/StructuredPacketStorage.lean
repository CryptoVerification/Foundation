module

public import Foundation.Oracle.Packet.ResponseResources
public import Foundation.Oracle.StructuredCodeFamilies

/-!
# Structural storage bounds for packet services

Apply packet storage estimates with varying source and native code.
The component and saved-value envelopes are evaluated on the actual
polynomial size profile, which need not be increasing.
-/

public section

namespace CryptoOracle.Interactive.PacketResponseResources
open StructuredCodeStorage

theorem increment_family {code : Nat → Code} (c : PolynomialCode code)
    {component begin ready state response : Nat → Nat}
    (hc : PolynomiallyBounded component) (hb : PolynomiallyBounded begin)
    (hr : PolynomiallyBounded ready) (hs : PolynomiallyBounded state)
    (hp : PolynomiallyBounded response) :
    PolynomiallyBounded (fun n => PacketResponseGrowth.increment (code n)
      (component n) (begin n) (ready n) (state n) (response n)) :=
  (((((c.addresses.add hc).add hb).add hr).add hs).add hp).add (PolynomiallyBounded.const 3)

theorem bitBoundWith_family {code : Nat → Code} {native : Nat → Machine.Program}
    (c : PolynomialCode code) (p : PolynomialProgram native)
    (component saved : Nat → Nat)
    (hc : ∀ f, PolynomiallyBounded f → PolynomiallyBounded (fun n => component (f n)))
    (hs : ∀ f, PolynomiallyBounded f → PolynomiallyBounded (fun n => saved (f n)))
    {initialSize horizon increment : Nat → Nat} (hSize : PolynomiallyBounded initialSize)
    (hTime : PolynomiallyBounded horizon) (hIncrement : PolynomiallyBounded increment) :
    PolynomiallyBounded (fun n => PacketResponseEncoding.bitBoundWith
      (code n) (native n) component saved (initialSize n) (horizon n) (increment n)) := by
  have cap := hSize.add (hTime.mul hIncrement)
  have blocks := (((PolynomiallyBounded.const 2).mul c.encoded).add
    ((PolynomiallyBounded.const 2).mul p.encoded)).add (PolynomiallyBounded.const 2)
  have data := (((PolynomiallyBounded.const 200).mul (cap.pow 2)).add
    ((PolynomiallyBounded.const 800).mul cap)).add (PolynomiallyBounded.const 400)
  exact blocks.add ((data.add ((PolynomiallyBounded.const 2).mul (hs _ cap))).add (hc _ cap))

theorem bitBound_family {code : Nat → Code} {native : Nat → Machine.Program}
    (c : PolynomialCode code) (p : PolynomialProgram native)
    {factor constant initialSize horizon increment : Nat → Nat}
    (hf : PolynomiallyBounded factor) (hk : PolynomiallyBounded constant)
    (hSize : PolynomiallyBounded initialSize) (hTime : PolynomiallyBounded horizon)
    (hIncrement : PolynomiallyBounded increment) :
    PolynomiallyBounded (fun n => PacketResponseEncoding.bitBound (code n) (native n)
      (factor n) (constant n) (initialSize n) (horizon n) (increment n)) := by
  have cap := hSize.add (hTime.mul hIncrement)
  have blocks := (((PolynomiallyBounded.const 2).mul c.encoded).add
    ((PolynomiallyBounded.const 2).mul p.encoded)).add (PolynomiallyBounded.const 2)
  exact blocks.add (((((PolynomiallyBounded.const 200).mul (cap.pow 2)).add
    (((PolynomiallyBounded.const 1000).add hf).mul cap)).add hk).add
      (PolynomiallyBounded.const 500))

end CryptoOracle.Interactive.PacketResponseResources
