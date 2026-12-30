module

public import Foundation.Isogeny.SIDH.Kernel
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Coordinates in an independent torsion pair
-/

@[expose] public section

namespace Isogeny.Torsion

variable {G : Type} [AddCommGroup G] {n : Nat}

theorem reduce_scalar {P : G} (h : n • P = 0) (a : Nat) : (a % n) • P = a • P := by
  have e := congrArg (fun i : Nat => i • P) (Nat.mod_add_div a n)
  simpa only [add_smul, Nat.mul_comm n, mul_smul, h, smul_zero, add_zero] using e

/-- Coordinates of the public basis in an additive group. -/
def coordinates [NeZero n] (B : SIDH.Basis G n) : ZMod n × ZMod n →+ G :=
  AddMonoidHom.mk' (fun z => z.1.val • B.p + z.2.val • B.q) (by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add,
      reduce_scalar B.left, reduce_scalar B.right, add_smul]
    abel)

theorem coordinates_injective [NeZero n] (B : SIDH.Basis G n) :
    Function.Injective (coordinates B) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ e
  obtain ⟨a, b⟩ := B.independent x.val y.val e
  have aux (x : ZMod n) (h : n ∣ x.val) : x = 0 := by
    have hx := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rwa [ZMod.natCast_zmod_val] at hx
  exact Prod.ext (aux x a) (aux y b)

end Isogeny.Torsion
