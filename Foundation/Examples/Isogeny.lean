module

import Foundation.Isogeny.SQIsign

meta import Foundation.Isogeny.SQIsign.Matrix
meta import Foundation.Isogeny.SQIsign.Wire

/-!
# SQIsign wire and matrix regression tests

The wire tests use syntactic fixtures. The arithmetic examples check group certificates.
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

-- A full high byte is valid at 304 bits. The two other widths have unused bits.
#guard ((word 304).decode (List.replicate 37 0 ++ [0x80])).map BitVec.toNat ==
  some (2 ^ 303)
#guard ((word 198).decode (List.replicate 24 0 ++ [0x40])).isNone
#guard ((word 402).decode (List.replicate 50 0 ++ [4])).isNone

-- Two copies of an order-three point cannot certify a rank-two subgroup.
example : Base.Small.check levelI.p 3
    ⟨Base.LI.witnesses.first, Base.LI.witnesses.first⟩ = false := by decide +kernel

-- Each point is killed by nine, but the pair does not have order nine.
example : Base.Small.check levelI.p 9 Base.LI.witnesses = false := by decide +kernel

-- Falsifying an ordinate invalidates the certificate.
example : Base.Small.check levelI.p 3
    ⟨(Base.LI.witnesses.first.1, (0, 0)), Base.LI.witnesses.second⟩ = false := by decide +kernel

section Small

open SQIsign.Hints SQIsign.Hints.Example
open scoped Isogeny.Modulus

-- Distinguish all three pivots, the last-coordinate exception and a bad determinant.
example : Theta.split (F := ZMod 7) ⟨1,2,3,6⟩ = some ((1,2),1,3) := by decide +kernel
example : Theta.split (F := ZMod 7) ⟨0,2,0,6⟩ = some ((0,2),2,6) := by decide +kernel
example : Theta.split (F := ZMod 7) ⟨0,0,3,6⟩ = some ((3,6),0,3) := by decide +kernel
example : Theta.split (F := ZMod 7) ⟨0,0,0,1⟩ = none := by decide +kernel
example : Theta.split (F := ZMod 7) ⟨1,2,3,5⟩ = none := by decide +kernel
example : Theta.null (F := ZMod 7) ⟨0,2,0,6⟩ = none := by decide +kernel
example : Theta.coefficient (F := ZMod 7) 1 6 = none := by decide +kernel

-- First index on ties, imaginary component first, and a nonsquare coefficient.
example : Theta.choose (p := 7) (fun _ => 0) = 0 := by decide +kernel
example : Theta.choose (p := 7) (fun j => if j = 2 ∨ j = 4 then ⟨0,1⟩ else ⟨6,0⟩) = 2 :=
  by decide +kernel
example : ∃ w, search (p := 7) ⟨1,2⟩ = some w := nonsquare_search (by decide +kernel)

-- β has norm 15. The conjugate generator gives the ideal of norm 5.
example : Quat.HasNorm (Deuring.pair
    (Quat.bar (Quat.entry 7 (Quat.lattice 3 1 0 (0,1,1,0)))) 5) 5 := by
  have ok : Quat.valid 7 3 1 0 := by unfold Quat.valid; decide
  exact (Quat.norms ok (Quat.sample_mem 7 3 1 0 (0,1,1,0)) (by decide) (m := 5)
    (by decide) (by decide) (by decide +kernel)).2

-- Content two, successful direct conversion, failed norm test and zero input.
example : Quat.trial 7 3 2 (2,4,2,0) = some ((1,2,1,0),3,2,2) := by decide +kernel
example : Quat.trial 7 3 6 (2,4,2,0) = none := by decide +kernel
example : Quat.trial 7 3 2 (0,0,0,0) = none := by decide +kernel

-- The two norms can coincide. The direct branch sends β̄ to (2,2) modulo 3.
example (z : Quat.order 7) :
    z ∈ Deuring.pair (Quat.bar (Quat.generator 7 1 2)) 3 ↔
      ∃ a ∈ Quat.inert 7 3 1 2, a * Quat.bar (Quat.generator 7 1 2) = 3 • z := by
  have h : Quat.norm 7 (Quat.generator 7 1 2).val = (3 : ℚ) * 3 := by decide +kernel
  have e : Quat.bar (Quat.generator 7 1 2) = Quat.entry 7 (1,-2,-1,0) := by
    apply Subtype.ext
    ext <;> decide +kernel
  have run : Quat.oddDirect 3 (1,-2,-1,0) = some (2,2) := by decide +kernel
  have out := Quat.direct_output (n := 3) (m := 3) (by decide) h e run
  exact Quat.equivalent_inert (Ideal.subset_span (Set.mem_insert _ _))
    (by decide) (by decide) out h z

-- Both sign choices of the odd lift and the even-root branch.
example : Quat.ordinate 3 1 false = 0 ∧ Quat.ordinate 3 1 true = 2 ∧
    Quat.ordinate 5 2 false = 3 ∧ Quat.ordinate 5 2 true = 1 := by decide +kernel

example (s : Bool) :
    Nat.card (Quat.order 7 ⧸ (Quat.inert 7 3 1 (Quat.ordinate 3 1 s)).toAddSubgroup) = 9 :=
  Quat.index 7 (by decide) (Quat.proposal (by decide : Odd 3) (by decide : 1 < 3)
    (1 : Fin 3) (by decide) s).2

-- The order-64 example tests the public key bytes and both challenge words.
-- These parameters are for the arithmetic check only.
private abbrev small : Parameters := ⟨1, 7, 1⟩

private theorem ss : 7 ∣ affineCount A := by
  have h := maximal.size
  rw [Base.count_eq A maximal.regular] at h
  omega

private def point : Field.Curve 7 := ⟨A, maximal.regular, ss⟩

example : ∃ U, SQIsign.Key.read small [1, 0, 5] = some (point, U) ∧
    ∃ B : SIDH.Basis (Points A) 8, Encodes U B ∧
      ∀ c : BitVec 1, addOrderOf (Challenge.generator B c) = 2 ∧
        X (Challenge.generator B c) ≠ 0 := by
  have run : toHint A 3 0 = some (raw A 3 (candidate A true 2), unpack 5) := by
    simp only [toHint, show search A = some 2 by decide +kernel,
      show flag A = true by decide +kernel]
    rfl
  obtain ⟨key, B, enc, h⟩ :=
    SQIsign.Key.correct small point maximal (by change A ≠ 0; decide +kernel) le_rfl
      (by decide) run
  have bytes : (publicKey small).write ((Field.representation small).put point, unpack 5) =
      [1, 0, 5] := by rfl
  rw [bytes] at key
  refine ⟨_, key, B, enc, fun c => ?_⟩
  have ok := h c
  simp only [small, Nat.sub_self, pow_zero, one_smul] at ok
  exact ok

-- Derive the matrix and agreement of the stored and public kernels as well.
example : Key.Issued small point (ready.basis (j := 2) le_rfl) :=
  Key.issue (s := small) point maximal (by change A ≠ 0; decide +kernel) le_rfl (by decide)
    ⟨2, by decide, by decide, by change accepts A 2 = true; decide +kernel⟩ _

end Small
end Foundation.Examples.Isogeny
