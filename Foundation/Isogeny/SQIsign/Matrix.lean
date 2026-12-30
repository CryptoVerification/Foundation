module

public import Foundation.Isogeny.SQIsign.Basis
public import Foundation.Isogeny.Torsion.Coordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix arithmetic for SetChangeOfBasisMatrix

All entries are unsigned words. Inversion uses an adjugate over Z/(2^e).
The action applies to any pair of points annihilated by the modulus.
-/

@[expose] public section

namespace SQIsign.Kani

open Isogeny

variable {e : Nat} {G : Type} [AddCommGroup G]

/-- Read a transmitted word as a residue. -/
def value (m : Matrix e) (i : Fin 4) : ZMod (2 ^ e) := (m i).toNat

/-- Reduce each component to the required bit width. -/
def words (a b c d : ZMod (2 ^ e)) : Matrix e := fun i =>
  BitVec.ofNat e (if i = 0 then a.val else if i = 1 then b.val else if i = 2 then c.val else d.val)

theorem components (a b c d : ZMod (2 ^ e)) :
    value (words (e := e) a b c d) 0 = a ∧ value (words (e := e) a b c d) 1 = b ∧
    value (words (e := e) a b c d) 2 = c ∧ value (words (e := e) a b c d) 3 = d := by
  simp [value, words]

theorem value_injective (m n : Matrix e) (h : ∀ i, value m i = value n i) : m = n := by
  funext i
  have t := congrArg ZMod.val (h i)
  apply BitVec.eq_of_toNat_eq
  simpa only [value, ZMod.val_natCast, Nat.mod_eq_of_lt (m i).isLt,
    Nat.mod_eq_of_lt (n i).isLt] using t

/-- Product in the same row-major order as the signature fields. -/
def product (m n : Matrix e) : Matrix e :=
  let a := value m
  let b := value n
  words (a 0 * b 0 + a 1 * b 2) (a 0 * b 1 + a 1 * b 3)
    (a 2 * b 0 + a 3 * b 2) (a 2 * b 1 + a 3 * b 3)

/-- Identity at every precision. -/
def identity (e : Nat) : Matrix e := words 1 0 0 1

/-- Determinant modulo the matrix precision. -/
def det (m : Matrix e) : ZMod (2 ^ e) := value m 0 * value m 3 - value m 1 * value m 2

/-- Inversion is used only under the odd determinant check. -/
def inverse (m : Matrix e) : Matrix e :=
  let u := (det m)⁻¹
  words (value m 3 * u) (-value m 1 * u) (-value m 2 * u) (value m 0 * u)

private theorem component (a b c d : ZMod (2 ^ e)) (i : Fin 4) :
    value (words (e := e) a b c d) i =
      if i = 0 then a else if i = 1 then b else if i = 2 then c else d := by
  fin_cases i <;> simp +decide [value, words]

theorem invert (m : Matrix e) (odd : Odd (det m).val) :
    product m (inverse m) = identity e ∧ product (inverse m) m = identity e := by
  have h := ZMod.mul_inv_eq_gcd (det m)
  rw [((Nat.coprime_two_right.mpr odd).pow_right e).gcd_eq_one, Nat.cast_one] at h
  have z : (value m 0 * value m 3 - value m 1 * value m 2) * (det m)⁻¹ = 1 := h
  constructor <;> apply value_injective <;> intro i <;> fin_cases i <;>
    simp +decide [product, inverse, identity, component] <;>
    first | ring1 | rw [← z]; ring

private theorem val_component (m : Matrix e) (i : Fin 4) : (value m i).val = (m i).toNat := by
  rw [value, ZMod.val_natCast, Nat.mod_eq_of_lt (m i).isLt]

private theorem sum_smul {x : G} (hx : (2 ^ e : Nat) • x = 0) (a b c d : ZMod (2 ^ e)) :
    (a * b + c * d).val • x = b.val • a.val • x + d.val • c.val • x := by
  rw [ZMod.val_add, Torsion.reduce_scalar hx, add_smul, ZMod.val_mul, ZMod.val_mul,
    Torsion.reduce_scalar hx, Torsion.reduce_scalar hx, mul_smul, mul_smul,
    smul_comm a.val b.val, smul_comm c.val d.val]

theorem act_product (P : G × G) (h : Bounded e P) (m n : Matrix e) :
    act (act P m) n = act P (product m n) := by
  have a : (2 ^ e : Nat) • P.1 = 0 := congrArg Prod.fst h
  have b : (2 ^ e : Nat) • P.2 = 0 := congrArg Prod.snd h
  unfold act
  simp only [← val_component (product m n)]
  simp +decide only [product, component, ite_true, ite_false, sum_smul a, sum_smul b,
    val_component, Prod.mk.injEq, smul_add]
  constructor <;> abel

theorem act_identity (P : G × G) (h : Bounded e P) : act P (identity e) = P := by
  have a : (2 ^ e : Nat) • P.1 = 0 := congrArg Prod.fst h
  have b : (2 ^ e : Nat) • P.2 = 0 := congrArg Prod.snd h
  have one : (1 : ZMod (2 ^ e)).val = 1 % 2 ^ e := by
    simpa using ZMod.val_natCast (n := 2 ^ e) 1
  unfold act
  simp only [← val_component (identity e)]
  simp +decide [identity, component, one, Torsion.reduce_scalar a, Torsion.reduce_scalar b]

theorem undo (P : G × G) (h : Bounded e P) (m : Matrix e) (odd : Odd (det m).val) :
    act (act P m) (inverse m) = P ∧ act (act P (inverse m)) m = P := by
  rw [act_product P h, act_product P h, (invert m odd).1, (invert m odd).2, act_identity P h]
  exact ⟨rfl, rfl⟩

theorem act_neg (P : G × G) (m : Matrix e) : act (-P) m = -act P m := by
  apply Prod.ext <;> simp [act, add_comm]

end SQIsign.Kani
