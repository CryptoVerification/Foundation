module

public import Foundation.Isogeny.SQIsign.Kernel
public import Foundation.SQIsign.Protocol
import Mathlib.Tactic.Module

/-!
# Transport of response bases through normalization

Matrices act by columns as in Algorithms 3.7–3.10. Scalar multiplication
uses the unsigned representatives, justified by the torsion precision.
-/

@[expose] public section

namespace SQIsign.Kani

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {e : Nat}

/-- A pair of points at the precision of the matrix. -/
def Bounded (e : Nat) (P : X × X) := (2 ^ e : Nat) • P = 0

/-- Column convention for ActOnBasis. -/
def act (P : X × X) (m : Matrix e) : X × X :=
  ((m 0).toNat • P.1 + (m 2).toNat • P.2, (m 1).toNat • P.1 + (m 3).toNat • P.2)

/-- Apply a homomorphism to both coordinates. -/
def along (f : X →+ Y) (P : X × X) := (f P.1, f P.2)

theorem natural (f : X →+ Y) (P : X × X) (m : Matrix e) :
    along f (act P m) = act (along f P) m := by
  simp [along, act]

private theorem neg {x : X} (h : (2 ^ e : Nat) • x = 0) (a : BitVec e) :
    (-a).toNat • x = -(a.toNat • x) := by
  rw [BitVec.toNat_neg]
  by_cases ha : a.toNat = 0
  · simp [ha]
  rw [Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  apply eq_neg_of_add_eq_zero_left
  rw [← add_smul, Nat.sub_add_cancel a.isLt.le, h]

theorem negate (P : X × X) (m : Matrix e) (h : Bounded e P) :
    act P (fun i => -m i) = -act P m := by
  have a : (2 ^ e : Nat) • P.1 = 0 := congrArg Prod.fst h
  have b : (2 ^ e : Nat) • P.2 = 0 := congrArg Prod.snd h
  simp only [act, neg a, neg b]
  apply Prod.ext <;> simp [add_comm]

/-- A choice of normalization cannot change the simultaneous x-only view. -/
theorem normalize_act (P : X × X) (m : Matrix e) (h : Bounded e P) :
    act P (normalize m) = act P m ∨ act P (normalize m) = -act P m := by
  unfold normalize
  split
  · exact .inl rfl
  exact .inr (negate P m h)

/-- Full padded torsion basis, with the lower torsion obtained by division by four. -/
structure Full (e : Nat) (P : X × X) : Prop where
  /-- Correct precision. -/
  bounded : Bounded (e + 2) P
  /-- Generation of the full padded torsion. -/
  span : ∀ x : X, (2 ^ (e + 2) : Nat) • x = 0 → ∃ i j : ℤ, x = i • P.1 + j • P.2
  /-- Geometric points admit division by four. -/
  divide : Function.Surjective (fun x : X => (4 : Nat) • x)

namespace Full

variable {P : X × X}

/-- An inverse on the two original generators suffices to transfer spanning. -/
theorem change (h : Full e P) (m u : Matrix (e + 2)) (inv : act (act P m) u = P) :
    Full e (act P m) where
  bounded := by
    have a : (2 ^ (e + 2) : Nat) • P.1 = 0 := congrArg Prod.fst h.bounded
    have b : (2 ^ (e + 2) : Nat) • P.2 = 0 := congrArg Prod.snd h.bounded
    apply Prod.ext <;> simp [act, smul_add, smul_comm (2 ^ (e+2) : Nat) _, a, b]
  span x hx := by
    obtain ⟨i, j, eq⟩ := h.span x hx
    rw [← inv] at eq
    refine ⟨i * (u 0).toNat + j * (u 1).toNat, i * (u 2).toNat + j * (u 3).toNat, ?_⟩
    rw [eq]
    unfold act
    module
  divide := h.divide

theorem spans (h : Full e P) : Diamond.Spans (2 ^ e) P.1 P.2 where
  left := by
    rw [← mul_smul, show (2 ^ e * 4 : Nat) = 2 ^ (e + 2) from (pow_add (2 : Nat) e 2).symm]
    exact congrArg Prod.fst h.bounded
  right := by
    rw [← mul_smul, show (2 ^ e * 4 : Nat) = 2 ^ (e + 2) from (pow_add (2 : Nat) e 2).symm]
    exact congrArg Prod.snd h.bounded
  all x hx := by
    obtain ⟨y, hy⟩ := h.divide x
    change (4 : Nat) • y = x at hy
    have hY : (2 ^ (e + 2) : Nat) • y = 0 := by
      rw [pow_add, mul_smul, show (2 ^ 2 : Nat) = 4 by decide, hy, hx]
    obtain ⟨i, j, e⟩ := h.span _ hY
    refine ⟨i, j, ?_⟩
    rw [← hy, e, smul_add, smul_comm (4 : Nat) i, smul_comm (4 : Nat) j]

end Full
end SQIsign.Kani
