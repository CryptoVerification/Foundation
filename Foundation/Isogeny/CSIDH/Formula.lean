module

public import Foundation.Isogeny.CSIDH.Torsion

/-!
# Montgomery quotient coefficient

For the nonzero abscissas x of a prime-order kernel, the affine formula is
τ(A − 3σ), where τ is the product of x and σ is the sum of x − 1/x.
The accumulator stores τ and τσ so it needs no division.
-/

@[expose] public section

namespace CSIDH

variable {K : Type} [Field K]

/-- Sum of kernel coordinates minus their inverses. -/
def traceSum (xs : List K) := (xs.map fun x => x - x⁻¹).sum

/-- Reference coefficient in the affine formula of CSIDH §8. -/
def coefficient (a : K) (xs : List K) := xs.prod * (a - 3 * traceSum xs)

/-- Division-free update for the product and scaled sum. -/
def update (x : K) (t : K × K) : K × K :=
  (t.1 * x, t.2 * x + t.1 * (x ^ 2 - 1))

/-- Evaluate the Montgomery quotient coefficient by field additions and products. -/
def evaluate (a : K) (xs : List K) :=
  let t := xs.foldr update (1, 0)
  a * t.1 - 3 * t.2

theorem accumulate (xs : List K) (h : ∀ x ∈ xs, x ≠ 0) :
    xs.foldr update (1, 0) = (xs.prod, xs.prod * traceSum xs) := by
  induction xs with
  | nil => simp [traceSum]
  | cons x xs ih =>
    have nz := h x List.mem_cons_self
    rw [List.foldr_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.prod_cons, show traceSum (x :: xs) = x - x⁻¹ + traceSum xs by simp [traceSum]]
    unfold update
    refine Prod.ext (mul_comm _ _) ?_
    change xs.prod * traceSum xs * x + xs.prod * (x ^ 2 - 1) =
      x * xs.prod * (x - x⁻¹ + traceSum xs)
    calc
      _ = x * xs.prod * (x + traceSum xs) - xs.prod := by ring
      _ = x * xs.prod * (x + traceSum xs) - xs.prod * (x * x⁻¹) := by
        rw [mul_inv_cancel₀ nz, mul_one]
      _ = _ := by ring

theorem evaluate_eq (a : K) (xs : List K) (h : ∀ x ∈ xs, x ≠ 0) :
    evaluate a xs = coefficient a xs := by
  simp only [evaluate, coefficient, accumulate xs h]
  ring

namespace Parameters

noncomputable section

variable (P : Parameters)

/-- The nonidentity multiples have indices 1 through ℓ − 1. -/
def kernel {a : P.Curve} (R : P.Point a) (l : ℕ) : List (ZMod P.p) :=
  (List.range (l - 1)).map fun k => P.abscissa ((k + 1) • R)

theorem kernel_length {a : P.Curve} (R : P.Point a) (l : ℕ) :
    (P.kernel R l).length = l - 1 := by simp [kernel]

theorem kernel_nonzero {a : P.Curve} {i : Fin P.degrees.length} {R : P.Point a}
    (h : addOrderOf R = P.degrees.get i) :
    ∀ x ∈ P.kernel R (P.degrees.get i), x ≠ 0 := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hk
  exact P.abscissa_ne h (Nat.succ_pos _) (by omega)

/-- The rational direction, with a generator provided by the group order. -/
def quotient (i : Fin P.degrees.length) (a : P.Curve) : ZMod P.p :=
  evaluate a.val (P.kernel (P.generator a i).choose (P.degrees.get i))

theorem quotient_eq (i : Fin P.degrees.length) (a : P.Curve) :
    P.quotient i a = coefficient a.val
      (P.kernel (P.generator a i).choose (P.degrees.get i)) :=
  evaluate_eq _ _ (P.kernel_nonzero (P.generator a i).choose_spec)

end
end Parameters
end CSIDH
