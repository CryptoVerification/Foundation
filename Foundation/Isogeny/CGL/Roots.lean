module

public import Foundation.Isogeny.CGL.Curve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two remaining choices of the CGL bit walk

Recentring at an unmarked root produces one of the two darts other than
the reverse of the incoming one. The proof does not require a simple graph.
-/

@[expose] public section

namespace CGL.Curve

variable {F : Type} [Field F] (E : Curve F)

/-- Coefficient conditions excluding the two exceptional j-invariants. -/
def Generic : Prop :=
  E.a ≠ 0 ∧ E.a ^ 2 - 3 * E.b ≠ 0 ∧ 2 * E.a ^ 2 - 9 * E.b ≠ 0

/-- Nonzero roots of the cubic, recorded by their symmetric functions. -/
structure Roots (r s : F) : Prop where
  /-- Negated sum. -/
  sum : E.a = -(r + s)
  /-- Product. -/
  prod : E.b = r * s

/-- Change x to x + r. -/
def mark (r : F) : Curve F := ⟨E.a + 3 * r, E.b + 2 * E.a * r + 3 * r ^ 2⟩

theorem generic_of_digest (h : E.Regular) (h0 : E.digest ≠ 0) (h1 : E.digest ≠ 1728) :
    E.Generic := by
  have hb := h.1
  have hu := sub_ne_zero.mpr (E.dart_ne h)
  have e : E.digest - 1728 =
      64 * E.dart * (2 * E.dart - 9) ^ 2 / (E.dart - 4) := by
    rw [digest, vertex]
    field_simp
    ring
  refine ⟨fun ha => h1 (sub_eq_zero.mp ?_), fun ha => h0 ?_, fun ha => h1 (sub_eq_zero.mp ?_)⟩
  · simp [e, dart, ha]
  · have hd : E.dart = 3 := (div_eq_iff hb).mpr (sub_eq_zero.mp ha)
    simp [digest, vertex, hd]
  · have hd : 2 * E.dart - 9 = 0 := by
      rw [dart, ← mul_div_assoc, sub_eq_zero, div_eq_iff hb]
      exact sub_eq_zero.mp ha
    simp [e, hd]

variable {E} {r s : F}

theorem roots {u : F} (h : u ^ 2 + E.a * u + E.b = 0) : E.Roots u (-E.a - u) := by
  constructor
  · ring
  · linear_combination h

namespace Roots

theorem swap (h : E.Roots r s) : E.Roots s r :=
  ⟨by rw [h.sum, add_comm], by rw [h.prod, mul_comm]⟩

theorem first (h : E.Roots r s) (reg : E.Regular) : r ≠ 0 :=
  fun e => reg.1 (by rw [h.prod, e, zero_mul])

theorem different (h : E.Roots r s) (reg : E.Regular) : r - s ≠ 0 := by
  have e : E.disc = (r - s) ^ 2 := by
    rw [disc, h.sum, h.prod]
    ring
  exact fun eq => reg.2 (by rw [e, eq, zero_pow (by decide : 2 ≠ 0)])

theorem value (h : E.Roots r s) : r ^ 2 + E.a * r + E.b = 0 := by
  rw [h.sum, h.prod]
  ring

theorem translate (h : E.Roots r s) (x : F) : (E.mark r).rhs x = E.rhs (x + r) := by
  simp only [rhs, mark, h.sum, h.prod]
  ring

theorem mark_b (h : E.Roots r s) : (E.mark r).b = r * (r - s) := by
  simp only [mark, h.sum, h.prod]
  ring

theorem mark_disc (h : E.Roots r s) : (E.mark r).disc = s ^ 2 := by
  simp only [disc, mark, h.sum, h.prod]
  ring

theorem regular (h : E.Roots r s) (reg : E.Regular) : (E.mark r).Regular :=
  ⟨by rw [h.mark_b]; exact mul_ne_zero (h.first reg) (h.different reg),
    by rw [h.mark_disc]; exact pow_ne_zero _ (h.swap.first reg)⟩

private theorem digest_eq {C : Curve F} (reg : C.Regular) :
    C.digest = 256 * (C.a ^ 2 - 3 * C.b) ^ 3 / (C.b ^ 2 * C.disc) := by
  have hb := reg.1
  have hd := reg.2
  have hu := sub_ne_zero.mpr (C.dart_ne reg)
  rw [digest, vertex]
  field_simp
  simp only [dart, disc]
  field_simp

theorem same (h : E.Roots r s) (reg : E.Regular) : (E.mark r).digest = E.digest := by
  rw [digest_eq (h.regular reg), digest_eq reg]
  congr 1
  · simp only [mark, h.sum, h.prod]
    ring
  · simp only [mark, disc, h.sum, h.prod]
    ring

theorem no_reverse (h : E.Roots r s) (reg : E.Regular) (gen : E.Generic) :
    (E.mark r).dart ≠ E.dart := by
  have ht : 2 * s - r ≠ 0 := by
    intro bad
    apply gen.2.2
    rw [h.sum, h.prod]
    linear_combination (s - 2 * r) * bad
  rw [dart, dart, Ne, div_eq_div_iff (h.regular reg).1 reg.1, ← sub_eq_zero]
  have e : (E.mark r).a ^ 2 * E.b - E.a ^ 2 * (E.mark r).b =
      r * (2 * s - r) * (E.a ^ 2 - 3 * E.b) := by
    simp only [mark, h.sum, h.prod]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (h.first reg) ht) gen.2.1

theorem distinct (h : E.Roots r s) (reg : E.Regular) (gen : E.Generic) :
    (E.mark r).dart ≠ (E.mark s).dart := by
  rw [dart, dart, Ne, div_eq_div_iff (h.regular reg).1 (h.swap.regular reg).1, ← sub_eq_zero]
  have e : (E.mark r).a ^ 2 * (E.mark s).b - (E.mark s).a ^ 2 * (E.mark r).b =
      (r - s) * E.a * (E.a ^ 2 - 3 * E.b) := by
    simp only [mark, h.sum, h.prod]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (h.different reg) gen.1) gen.2.1

end Roots
end CGL.Curve
