module

public import Foundation.SQIsign.Reduction.Correctness

/-!
# The two generated programs discharge the closure premise
-/

@[expose] public section

namespace SQIsign.Reduction

open FiatShamir
open scoped ENNReal

variable {S : Nat → Suite} {M : Nat → Type} {G : ∀ n, Geometry (S n)}
    {E : ∀ n, Encoding (S n) (M n)}
    {I : PPT.Interface G} {two : ∀ n, (G n).TwoOpenings}
    {body : ∀ n, (S n).Key → (G n).Hint → PMF (S n).Body}

/-- A source-to-parts compiler with local certificates uniform across parameters.
It cannot choose different program fragments for different keys or adversary proofs. -/
structure Compiler (E : ∀ n, Encoding (S n) (M n)) (I : PPT.Interface G)
    (two : ∀ n, (G n).TwoOpenings) (body : ∀ n, (S n).Key → (G n).Hint → PMF (S n).Body) where
  /-- Only source syntax is available at compile time. -/
  parts : CHK.PPT.Code → Parts
  /-- Uniform error budget for the primitives of a given source. -/
  error : CHK.PPT.Code → Nat → ℝ≥0∞
  /-- The local approximation errors are negligible. -/
  small : ∀ p, Negligible (error p)
  /-- Per-primitive execution and one-step invariants. -/
  backend : ∀ (P : Program S M E) n,
    Backend (parts P.code) P.code n (error P.code n) (P.expanded n)
      ((G n).sound (two n)) ((G n).simulator (body n))
      (I.view n) (I.hints n) (I.witness n)

/-- A single pair of code trees works for every parameter and every valid
input batch. All iteration costs are polynomial in the source clock. -/
theorem Compiler.closed (C : Compiler E I two body) :
    Closed E G two body (PPT.tests I) (PPT.solvers I) := by
  intro P
  let B := C.parts P.code
  have small := C.small P.code
  have phase := small.add ((small.mul_polynomial P.code.polynomial).add small)
  have first := small.add phase
  constructor
  · refine ⟨B.observer P.code, fun n => observerError (P.code.time n) (C.error P.code n),
      first.add (first.add small), ?_⟩
    intro n v _
    exact ((C.backend P n).observer v).result
  · refine ⟨B.solver P.code, fun n => solverError (P.code.time n) (C.error P.code n),
      phase.add (first.add ((first.add first).add small)), ?_⟩
    intro n u hu
    exact ((C.backend P n).solver ⟨u, hu⟩).result

end SQIsign.Reduction
