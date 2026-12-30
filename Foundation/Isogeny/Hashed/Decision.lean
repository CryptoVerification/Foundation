module

public import Foundation.Isogeny.Hashed.Estimate
public import Foundation.Isogeny.Hashed.Swap

/-!
# A key-indistinguishability experiment

The bit output is independent of any freshness check. Classical requests
can be repeated. Each response is supplied by the same fixed side oracle.
-/

@[expose] public section

namespace Isogeny.Hashed

open QROM QROM.Program FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

/-- The final bit is the first component of the submitted answer. The
side oracle uses the second component and a fixed false tag. -/
abbrev Decision (I : Type) (b : Nat) (W R : Type) [Fintype I] [Fintype W] :=
  Program I b W R (Bool × Option (BitVec b))

namespace Decision

variable {I W R : Type} {b : Nat} [Fintype I] [Fintype W]
    (side : R → Option (BitVec b))

/-- Interpret classical calls and retain all quantum gates and measurements. -/
def close : Decision I b W R → Program I b W Unit Bool
  | .submit _ z => .submit () z.1
  | .gate g k => .gate g (close k)
  | .query k => .query (close k)
  | @Program.measure _ _ _ _ _ _ _ Y _ l k => .measure l fun y : Y => close (k y)
  | .draw μ k => .draw μ fun y => close (k y)
  | .sign r k => close (k (false, side r))

theorem budget (p : Decision I b W R) (q : Nat) (hq : p.Queries q) :
    (close side p).Queries q := by
  induction p generalizing q with
  | submit => exact True.intro
  | gate g k ih => exact ih q hq
  | query k ih => exact And.intro hq.1 (ih _ hq.2)
  | measure l k ih | draw _ k ih => exact fun y => ih y _ (hq y)
  | sign r k ih => exact ih _ _ (hq _)

variable (H : I → BitVec b) (ψ : Basis I b W → ℂ)

/-- Probability of a particular output bit. -/
def prob (p : Decision I b W R) (d : Bool) :=
  score H (fun _ => PMF.pure false) (fun _ y => y == d) (close side p) [] ψ

theorem total (p : Decision I b W R) :
    prob side H ψ p true + prob side H ψ p false = mass ψ := by
  unfold prob
  induction p generalizing ψ with
  | submit r z => rcases z with ⟨_ | _, y⟩ <;> simp [close, score]
  | gate g k ih | query k ih => simp only [close, score, ih, Gate.preserves]
  | measure l k ih =>
    simp only [close, score, ← Finset.sum_add_distrib, ih, measurement]
  | draw μ k ih => simp only [close, score, ← mean_add, ih, mean_const]
  | sign r k ih => exact ih _ _

/-- Expected number of marked queries in a run with the unmodified oracle. -/
def weight (p : Decision I b W R) (mark : I → Bool) :=
  exposure H (fun _ => PMF.pure false) mark (close side p) ψ

theorem bound (idle : Basis I b W) (p : Decision I b W R) (q : Nat) (hq : p.Queries q)
    (mark : I → Bool) (G : I → BitVec b) (same : ∀ i, mark i = false → H i = G i) :
    Estimate q (prob side G (ket idle) p) (prob side H (ket idle) p)
      (weight side H (ket idle) p mark) where
  real := (total _ _ _ _).trans (mass_ket _)
  ideal := (total _ _ _ _).trans (mass_ket _)
  compare _ m hm := one_way_to_hiding H _ mark G same _ (close side p) q
    (budget side p q hq) [] _ m hm

end Decision
end
end Isogeny.Hashed
