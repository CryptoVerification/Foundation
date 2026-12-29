module

import Foundation.Isogeny.SQIsign.Wire
import Foundation.Isogeny.SQIsign.Matrix

meta import Foundation.Isogeny.SQIsign.Matrix
meta import Foundation.Isogeny.SQIsign.Wire

/-!
# SQIsign wire and matrix regression tests

These are syntactic fixtures, with no private keys or signing randomness.
The decoder accepts canonical encodings before curve membership is checked.
-/

namespace Foundation.Examples.Isogeny

open SQIsign SQIsign.Wire

private def check (P : Parameters) (hp : 2 < P.p) (size offset : Nat) : Bool :=
  let a : Coefficient P := (⟨1, by omega⟩, ⟨2, hp⟩)
  let σ : Signature P := (BitVec.ofNat _ 0x0201,
    ⟨a, fun i => BitVec.ofNat _ (i.val + 1), (true, 3), (false, 4)⟩)
  let b := encode P σ
  let bad := encode P (σ.1, {σ.2 with matrix := invalidMatrix _})
  let over := little (fieldBytes P.p) P.p ++ b.drop (fieldBytes P.p)
  let c := b.drop (2 * fieldBytes P.p + 4 * octets (P.exponent + 2))
  let msg : Bytes := [0xde, 0xad, 0, 0xff]
  let h := hashInput P (a, (true, 3)) a msg
  b.length == size &&
    (decode P b).map (encode P) == some b &&
    (decode P bad).isNone &&
    (decode P over).isNone &&
    (decode P (b ++ [1])).isNone &&
    (decode P (b.drop 1)).isNone &&
    c.take 2 == [1, 2] &&
    c.drop (octets P.bits) == [7, 8] &&
    h.take 3 == [0x53, 0x51, 0x49] &&
    h.drop offset == msg &&
    (readInput P h).isSome &&
    (readInput P (0 :: h.drop 1)).isNone

#guard check levelI (by decide +kernel) 200 168
#guard check levelIII (by decide +kernel) 306 260
#guard check levelV (by decide +kernel) 406 340

private def matrixCheck (e : Nat) : Bool :=
  let m : Matrix e := Kani.words 3 4 2 5
  let inv := Kani.inverse m
  (List.finRange 4).all fun i =>
    Kani.product m inv i == Kani.identity e i && Kani.product inv m i == Kani.identity e i

#guard matrixCheck 198
#guard matrixCheck 304
#guard matrixCheck 402

end Foundation.Examples.Isogeny
