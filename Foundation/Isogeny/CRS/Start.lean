module

public import Foundation.Isogeny.CRS.DKS
public import Foundation.Isogeny.CRS.Security
import Mathlib.Tactic.Ring

/-!
# Starting curve for the DKS table

The paper's Montgomery coefficient determines an elliptic curve over the verified
prime. The endomorphism-order and trace obligations are isolated in `Domain`.
-/

@[expose] public section

namespace CRS.DKS

noncomputable section

/-- The published coefficient in the prime field. -/
def A : ZMod params.p := start

/-- The proposed ordinary Montgomery model. -/
def initial : WeierstrassCurve (ZMod params.p) := ⟨0, A, 0, 1, 0⟩

theorem discriminant : initial.Δ = 2 ^ 4 * (A ^ 2 - 4) := by
  simp only [initial, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem nonsingular : A ^ 2 ≠ 4 := by
  intro h
  have h' : ((start ^ 2 : ℕ) : ZMod params.p) = ((4 : ℕ) : ZMod params.p) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact h
  have e := congrArg ZMod.val h'
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show 4 < params.p by
    decide +kernel)] at e
  exact regular.2 e

instance : initial.IsElliptic := by
  constructor
  rw [discriminant, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ (Ring.two_ne_zero params.char))
    (sub_ne_zero.mpr nonsingular)

/-- The actual starting j-invariant in coefficient form. -/
theorem start_j : initial.j = 256 * (A ^ 2 - 3) ^ 3 / (A ^ 2 - 4) := by
  have c : initial.c₄ ^ 3 = 2 ^ 4 * (256 * (A ^ 2 - 3) ^ 3) := by
    simp only [initial, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', c,
    discriminant, mul_inv, mul_mul_mul_comm,
    inv_mul_cancel₀ (pow_ne_zero 4 (Ring.two_ne_zero params.char)), one_mul, div_eq_mul_inv,
    mul_comm]

/-- Remaining input that identifies the component of the ordinary graph. -/
structure Domain where
  /-- Invariants of the specified trace and endomorphism order. -/
  member : ZMod params.p → Prop
  /-- Every member passes the intrinsic trace and invariant checks. -/
  valid : ∀ j, member j → params.Valid j
  /-- The published starting identifier belongs to the selected component. -/
  contains : member initial.j

/-- Fix the 53-row table and the initial curve. -/
def Domain.graph (D : Domain) : Graph params where
  member := D.member
  ordinary := D.valid
  start := initial.j
  initial := D.contains
  rows := rows
  checked := checked

/-- Agreement on the DKS parameter set under local directed-step correctness. -/
theorem agreement (D : Domain) [MulAction params.Group D.graph.Vertex]
    (E : Engine D.graph) (s t : D.graph.Secret) :
    ∃ j, E.derive s (E.key t) = some j ∧ E.derive t (E.key s) = some j :=
  E.correct s t

open Foundation.Probability

/-- Passive security for the published table, retaining the exact two sampler errors. -/
theorem passive (D : Domain) [MulAction params.Group D.graph.Vertex]
    (E : Engine D.graph) (T : View params → PMF Bool) (μ : PMF D.graph.Vertex) :
    let δ := ENNReal.ofReal (finiteVariation μ (uniform D.graph.Vertex))
    E.advantage T ≤ E.iwd (observe D.graph T) +
      (E.ddh (observe D.graph T) + (δ + (E.iwd (replace μ (observe D.graph T)) + δ))) :=
  E.variation T μ

end
end CRS.DKS
