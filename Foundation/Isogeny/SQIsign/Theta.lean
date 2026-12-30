module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# SQIsign §4.5.7, product theta coordinates

The test for a null point is stricter than the test for an evaluated
point. In particular Algorithm 4.129 rejects (0,0,0,t) for every t.
-/

@[expose] public section

namespace SQIsign.Theta

/-- Four homogeneous theta coordinates. -/
structure Point (F : Type) where
  x : F
  y : F
  z : F
  t : F
  deriving DecidableEq

variable {F : Type} [Field F]

def scale (a : F) (P : Point F) : Point F := ⟨a*P.x,a*P.y,a*P.z,a*P.t⟩

/-- Hadamard transform, Algorithm 4.107. -/
def hadamard (P : Point F) : Point F :=
  ⟨P.x+P.y+P.z+P.t, P.x-P.y+P.z-P.t, P.x+P.y-P.z-P.t, P.x-P.y-P.z+P.t⟩

theorem twice (P : Point F) : hadamard (hadamard P) = scale 4 P := by
  simp only [hadamard, scale, Point.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Algorithm 4.127 in ordinary and dual coordinates. -/
def convert (dual : Bool) (P : Point F) : Point F :=
  if dual then ⟨P.x+P.z,P.y+P.t,P.y-P.t,P.x-P.z⟩
  else ⟨P.x+P.y,P.x-P.y,P.z-P.t,P.z+P.t⟩

theorem convert_dual (P : Point F) :
    convert true (hadamard P) = scale 2 (convert false P) := by
  simp only [convert, hadamard, scale, if_true, Bool.false_eq_true, if_false, Point.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Product coordinates ordered as in Equations (12) and (13). -/
def product (a b : F × F) : Point F :=
  ⟨a.1*b.1,a.2*b.1,a.1*b.2,a.2*b.2⟩

def RankOne (P : Point F) := P.x * P.t = P.y * P.z

theorem rank (a b : F × F) : RankOne (product a b) := by
  simp only [RankOne, product]
  ring

variable [DecidableEq F]

/-- Algorithm 4.129, lines 3–23. -/
def split (P : Point F) : Option ((F × F) × F × F) :=
  if P.x * P.t ≠ P.y * P.z then none
  else if P.x ≠ 0 then some ((P.x,P.y),P.x,P.z)
  else if P.y ≠ 0 then some ((P.x,P.y),P.y,P.t)
  else if P.z ≠ 0 then some ((P.z,P.t),P.x,P.z)
  else none

theorem split_iff (P : Point F) :
    (split P).isSome = true ↔ RankOne P ∧ (P.x ≠ 0 ∨ P.y ≠ 0 ∨ P.z ≠ 0) := by
  unfold split RankOne
  split_ifs <;> simp_all

theorem reconstruct {P : Point F} {a b : F × F} (out : split P = some (a,b)) :
    ∃ k : F, k ≠ 0 ∧ product a b = scale k P := by
  unfold split at out
  split_ifs at out with det x y z
  · cases out
    refine ⟨P.x, x, ?_⟩
    simp only [product, scale, Point.mk.injEq]
    exact ⟨trivial, mul_comm _ _, trivial, (not_ne_iff.mp det).symm⟩
  · cases out
    refine ⟨P.y, y, ?_⟩
    simp only [product, scale, Point.mk.injEq]
    exact ⟨mul_comm _ _, trivial, not_ne_iff.mp det, trivial⟩
  · cases out
    refine ⟨P.z, z, ?_⟩
    simp only [product, scale, Point.mk.injEq]
    exact ⟨trivial, (mul_comm _ _).trans ((not_ne_iff.mp det).trans (mul_comm _ _)), trivial, mul_comm _ _⟩

/-- Null-point test of Algorithm 4.128. -/
def null (P : Point F) : Option ((F × F) × F × F) :=
  if P.x = 0 ∨ P.y = 0 ∨ P.z = 0 then none else split P

theorem null_iff (P : Point F) :
    (null P).isSome = true ↔ RankOne P ∧ P.x ≠ 0 ∧ P.y ≠ 0 ∧ P.z ≠ 0 := by
  unfold null
  split <;> simp only [split_iff, Option.isSome_none, Bool.false_eq_true] <;> tauto

/-- Algorithm 4.125, including its exceptional denominator. -/
def coefficient (a b : F) : Option (F × F) :=
  if b^4 = a^4 then none else some (2*(a^4+b^4), b^4-a^4)

theorem smooth {a b A C : F} (odd : (2 : F) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (out : coefficient a b = some (A,C)) : C ≠ 0 ∧ (A/C)^2 ≠ 4 := by
  unfold coefficient at out
  split at out
  · contradiction
  rename_i h
  cases out
  have nz := sub_ne_zero.mpr h
  refine ⟨nz, fun eq => ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ nz)] at eq
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 4 odd) (pow_ne_zero 4 ha)) (pow_ne_zero 4 hb)
  linear_combination eq

end SQIsign.Theta
