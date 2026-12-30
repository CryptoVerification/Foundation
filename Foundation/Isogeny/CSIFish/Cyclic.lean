module

public import Foundation.Isogeny.CSIFish.Protocol
public import Foundation.Isogeny.CSIDH.Curves
public import Mathlib.GroupTheory.OrderOfElement

/-!
# CSI-FiSh over the CSIDH order and Montgomery coefficient model

The generator has a specified ideal class and order. The only twist
compatibility hypothesis is for a single positive step. The modular law,
freeness of the scalar orbit, and inversion for arbitrary exponents follow.
-/

@[expose] public section

namespace CSIFish

open CSIDH
noncomputable section

/-- Number-theoretic inputs for a cyclic presentation. In particular,
the asserted order of the distinguished ideal is an explicit hypothesis. -/
structure Cyclic (D : Parameters) [MulAction D.Group D.Curve] (N : ℕ) where
  /-- Index of the chosen split prime. -/
  index : Fin D.degrees.length
  /-- Order of its ideal class in the nonmaximal order. -/
  order : orderOf (D.generators index) = N
  /-- Freeness at the zero Montgomery coefficient. -/
  free : Function.Injective (fun g : D.Group => g • D.base)
  /-- Twisting a positive step gives the negative step on the twist. -/
  reverse : ∀ x : D.Curve, D.twist (D.generators index • x) =
    backward (D.odd index) (D.factor index) • D.twist x

namespace Cyclic

variable {D : Parameters} [MulAction D.Group D.Curve] {N : ℕ} [NeZero N]
    (C : Cyclic D N)

/-- Ideal class represented by a canonical residue. -/
def ideal (a : ZMod N) := D.generators C.index ^ a.val

omit [NeZero N] in
theorem ideal_zero : C.ideal 0 = 1 := by simp [ideal]

theorem ideal_add (a b : ZMod N) : C.ideal (a + b) = C.ideal a * C.ideal b := by
  simp only [ideal, ZMod.val_add]
  rw [← pow_add]
  simpa only [C.order] using pow_mod_orderOf (D.generators C.index) (a.val + b.val)

theorem ideal_neg (a : ZMod N) : C.ideal (-a) = (C.ideal a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← C.ideal_add, neg_add_cancel, C.ideal_zero])

theorem ideal_injective : Function.Injective C.ideal := by
  intro a b h
  apply ZMod.val_injective N
  have eq : a.val % orderOf (D.generators C.index) = b.val % orderOf (D.generators C.index) :=
    pow_inj_mod.mp h
  simpa only [C.order, Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)]
    using eq

omit [NeZero N] in
theorem twist_pow (n : ℕ) (x : D.Curve) :
    D.twist (D.generators C.index ^ n • x) =
      (D.generators C.index ^ n)⁻¹ • D.twist x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, C.reverse, CSIDH.inverse, ih, ← mul_smul, mul_inv_rev,
      mul_comm]
    rfl

/-- Inversion of the signed index on every scalar in the base orbit. -/
theorem twist (a : ZMod N) :
    D.twist (C.ideal a • D.base) = C.ideal (-a) • D.base := by
  rw [C.ideal_neg, ideal, C.twist_pow, D.twist_base]

/-- The action on scalars modulo N, instantiated on validated Montgomery curves. -/
def suite (keys rounds : ℕ) : Suite where
  G := ZMod N
  Curve := D.Curve
  base := D.base
  act := fun k x => C.ideal k • x
  zero := by intro x; rw [C.ideal_zero, one_smul]
  add := by intro a b x; rw [C.ideal_add, mul_smul]
  free := fun _ _ e => C.ideal_injective (C.free e)
  twist := D.twist
  neg := C.twist
  keys := keys
  rounds := rounds

/-- Any signed exponent representative with the certified ideal product
computes the same verifier action by the individual CSIDH steps. -/
theorem walk {m : ℕ} (A : Action D.Group D.Curve D.degrees.length)
    (prime : A.prime = D.generators) (e : Secret D.degrees.length m)
    (a : ZMod N) (rep : classOf D.generators e = C.ideal a) (x : D.Curve)
    (keys rounds : ℕ) :
    A.walk e x = (C.suite keys rounds).act a x := by
  rw [A.walk_eq, prime, rep]
  rfl

end Cyclic
end
end CSIFish
