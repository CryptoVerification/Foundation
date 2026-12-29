module

public import Foundation.UC.Family
public import Foundation.UC.Shared.Link

/-!
# Replacing shared-state sessions

An untouched observer can be linked through its identity certificate. A deployment may
also implement a whole collection of ideal sessions with a nonzero joint error.
-/

@[expose] public section

namespace UC

open scoped ENNReal

variable {G : Type} {H K A B C D : Port}

/-- A context that reads and writes the same store can be retained unchanged. -/
noncomputable def Shared.identity (W : Shared G H A) :
    W.Implements W (.copy A) where
  state x := (x, ())
  init := by
    simp only [joint, Converter.copy, PMF.pure_map]
    rfl
  honest := by
    intro q s
    rfl
  network := by
    intro q s
    simp only [install, Converter.copy, Script.run, PMF.map_bind, PMF.pure_map]
    rfl

theorem Shared.Implements.frame {R : Shared G H A} {F : Shared G H B} {a : Converter B A}
    (h : R.Implements F a) (U : Shared G K C) (μ : PMF G) :
    Realizes ((R.link U).close μ) ((F.link U).close μ) 0 :=
  h.compose U.identity μ

/-- Replace a joint implementation once, then replace each virtual session. A shared
implementation must realize the entire tagged interface, including correlations. -/
theorem Realizes.joint {k : Nat} {U : World (H.copies k) C} {R : World H A}
    {F : World H B} {V : World K D} {ε δ η : ℝ≥0∞}
    (deployment : Realizes U (R.copies k) ε) (session : Realizes R F δ)
    (p : Converter (H.copies k) K) (outer : Realizes ((F.copies k).wrap p) V η) :
    Realizes (U.wrap p) V (ε + k * δ + η) :=
  ((deployment.trans (session.copies k)).wrap p).trans outer

end UC
