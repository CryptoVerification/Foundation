module

public import Foundation.Isogeny.CSIFish.Parameters
public import Foundation.Isogeny.CSIDH.Protocol

/-!
# CSI-FiSh via the CSIDH geometric correspondence

Once the correspondence is fixed, only the order of the distinguished
ideal is needed to obtain the cyclic scalar presentation. Every choice
of a representative for a scalar leads to the same Montgomery coefficient.
-/

@[expose] public section

namespace CSIFish

open CSIDH
noncomputable section

variable {P : Parameters} (T : Correspondence P)

/-- The correspondence supplies freeness at the distinguished coefficient. -/
theorem free :
    letI := T.act
    Function.Injective (fun g : P.Group => g • P.base) := by
  intro a b h
  change T.label (a * T.label.symm P.base) = T.label (b * T.label.symm P.base) at h
  exact mul_right_cancel (T.label.injective h)

/-- Twisting conjugates each positive ideal-class step to its inverse. -/
theorem reverse (i : Fin P.degrees.length) (x : P.Curve) :
    letI := T.act
    P.twist (P.generators i • x) =
      backward (P.odd i) (P.factor i) • P.twist x := by
  change P.twist (T.label (P.generators i * T.label.symm x)) =
    T.label (backward (P.odd i) (P.factor i) * T.label.symm (P.twist x))
  obtain ⟨g, rfl⟩ := T.label.surjective x
  rw [T.label.symm_apply_apply, T.twist, T.twist, T.label.symm_apply_apply, inverse,
    mul_inv_rev, mul_comm]
  rfl

/-- A certified order lifts the geometric data to a scalar action. -/
def presentation (i : Fin P.degrees.length) (n : Nat) (order : orderOf (P.generators i) = n) :
    letI := T.act
    Cyclic P n :=
  letI := T.act
  ⟨i, order, free T, reverse T i⟩

/-- Arithmetic agreement for any supplied short representative at every
starting curve. Here the walk uses the positive and negative kernel formulas. -/
theorem coefficient {n m : Nat} [NeZero n] (i : Fin P.degrees.length)
    (order : orderOf (P.generators i) = n) (e : Secret P.degrees.length m)
    (a : ZMod n) (rep : classOf P.generators e = P.generators i ^ a.val) (x : P.Curve)
    (keys rounds : Nat) :
    letI := T.act
    T.walk.walk e x = ((presentation T i n order).suite keys rounds).act a x := by
  let := T.act
  exact (presentation T i n order).walk T.walk rfl e a rep x keys rounds

namespace Level512

/-- The public order hypothesis specialized to the degree-three ideal. -/
theorem certificate (C : Correspondence D) (order : orderOf (D.generators first) = N) :
    letI := C.act
    Certificate :=
  let := C.act
  ⟨order, free C, reverse C first⟩

end Level512
end
end CSIFish
