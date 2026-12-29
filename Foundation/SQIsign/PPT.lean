module

public import Foundation.SQIsign.Reduction.Closure

/-!
# Classical security on the uniform machine model
-/

@[expose] public section

namespace SQIsign.PPT

open FiatShamir
open scoped ENNReal

variable {S : Nat → Suite} {M : Nat → Type} {E : ∀ n, Encoding (S n) (M n)}
    {G : ∀ n, Geometry (S n)}

/-- Compile both reductions from local execution certificates. -/
theorem secure (I : Interface G) (two : ∀ n, (G n).TwoOpenings)
    (body : ∀ n, (S n).Key → (G n).Hint → PMF (S n).Body)
    (μ : ∀ n, PMF (S n).Curve) {ρ δ : Nat → ℝ≥0∞}
    (bits : ∀ᶠ n in Filter.atTop, n ≤ (S n).params.bits)
    (law : ∀ n k, k ∈ (S n).keygen.support → ((S n).commit k.1 k.2).map Prod.fst = μ n)
    (mass : ∀ n a, Foundation.Probability.eventProb (G n).stationary (· = a) ≤ ρ n)
    (mixing : ∀ n, Close (μ n) (G n).stationary (δ n))
    (light : Negligible ρ) (near : Negligible δ)
    (privacy : HintWHVZK (protocols S) (fun n => (G n).hints (μ n))
      (fun n => (G n).simulator (body n)) (tests I))
    (hard : HardWithHints (protocols S) (fun n => (G n).OneEnd) (fun n => (G n).hsim)
      (solvers I))
    (compiler : Reduction.Compiler E I two body) (P : Program S M E) :
    Negligible (fun n => Foundation.Probability.winProb ((S n).game (P.attack n))) :=
  SQIsign.secure G two body μ bits law mass mixing light near privacy hard compiler.closed P

end SQIsign.PPT
