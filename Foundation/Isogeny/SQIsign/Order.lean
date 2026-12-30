module

public import Foundation.Isogeny.Quadratic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The order O₀ of SQIsign v3.0, Table 3

Use rational quaternions with i² = -1, j² = -p. Integral coordinates
are in the ordered basis 1, i, (i+j)/2, (1+ij)/2. This construction
proves closure and integrality independently of maximality.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny QuaternionAlgebra

/-- The rational quaternion algebra of the specification. -/
abbrev B (p : Nat) := QuaternionAlgebra ℚ (-1) 0 (-(p : ℚ))

/-- Integral coordinates in O₀. -/
abbrev Coeff := ℤ × ℤ × ℤ × ℤ

variable (p : Nat)

/-- The ordered lattice embedding of §4.3.1.2. -/
def embed (v : Coeff) : B p :=
  let (a,b,c,d) := v
  ⟨a + (d : ℚ) / 2, b + (c : ℚ) / 2, c / (2 : ℚ), d / (2 : ℚ)⟩

theorem injective : Function.Injective (embed p) := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
  simp only [embed, QuaternionAlgebra.mk.injEq] at eq
  obtain ⟨r,s,t,u⟩ := eq
  have hc : c = g := by exact_mod_cast (show (c : ℚ) = g by linarith)
  have hd : d = h := by exact_mod_cast (show (d : ℚ) = h by linarith)
  subst g h
  simp_all

/-- Reduced norm on the ambient rational algebra. -/
def norm (x : B p) := x.re ^ 2 + x.imI ^ 2 + p * (x.imJ ^ 2 + x.imK ^ 2)

theorem conjugate (x : B p) : star x * x = algebraMap ℚ (B p) (norm p x) := by
  ext <;> simp [norm, algebraMap_eq] <;> ring

theorem norm_mul (x y : B p) : norm p (x * y) = norm p x * norm p y := by
  simp [norm]
  ring

/-- Integer coefficients of the product. -/
def product (v w : Coeff) : Coeff :=
  let (a,b,c,d) := v
  let (e,f,g,h) := w
  let t : ℤ := ((p + 1) / 4 : Nat)
  (a*e - b*f - b*g - t*(c*g + d*h), a*f + b*e + b*h + t*(c*h - d*g),
    a*g + d*g - b*h + c*e + d*f, a*h + d*h + b*g - c*f + d*e)

variable [m : Modulus p]

private theorem quarter : (p : ℚ) = 4 * ((((p + 1) / 4 : Nat) : ℤ) : ℚ) - 1 := by
  have h := m.residue
  have e : p + 1 = 4 * ((p + 1) / 4) := by omega
  simp only [Int.cast_natCast]
  exact eq_sub_of_add_eq (by exact_mod_cast e)

theorem embed_mul (v w : Coeff) : embed p (product p v w) = embed p v * embed p w := by
  rcases v with ⟨a,b,c,d⟩
  rcases w with ⟨e,f,g,h⟩
  ext <;> simp [embed, product] <;> try rw [quarter p]
  all_goals push_cast; ring

/-- O₀ as a subring, so its left ideals are ordinary mathlib ideals. -/
def order : Subring (B p) where
  carrier := Set.range (embed p)
  zero_mem' := ⟨(0,0,0,0), by ext <;> simp [embed]⟩
  one_mem' := ⟨(1,0,0,0), by ext <;> simp [embed]⟩
  neg_mem' := by
    rintro _ ⟨⟨a,b,c,d⟩, rfl⟩
    exact ⟨(-a,-b,-c,-d), by ext <;> simp [embed] <;> ring⟩
  add_mem' := by
    rintro _ _ ⟨⟨a,b,c,d⟩, rfl⟩ ⟨⟨e,f,g,h⟩, rfl⟩
    exact ⟨(a+e,b+f,c+g,d+h), by ext <;> simp [embed] <;> ring⟩
  mul_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨product p v w, embed_mul p v w⟩

/-- Integral coordinates of the conjugate. -/
theorem conjugate_mem (x : order p) : star x.val ∈ order p := by
  rcases x with ⟨_, ⟨⟨a,b,c,d⟩, rfl⟩⟩
  exact ⟨(a+d,-b,-c,-d), by ext <;> simp [embed] <;> ring⟩

theorem integral (x : order p) :
    ∃ n t : ℤ, norm p x.val = n ∧ 2 * x.val.re = t := by
  rcases x with ⟨_, ⟨⟨a,b,c,d⟩, rfl⟩⟩
  refine ⟨a^2 + b^2 + a*d + b*c + (((p+1)/4 : Nat) : ℤ) * (c^2+d^2), 2*a+d, ?_, ?_⟩
  · simp only [norm, embed]
    push_cast
    rw [quarter p]
    push_cast
    ring
  · simp [embed]
    ring

end SQIsign.Quat
