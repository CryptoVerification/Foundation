module

public import Foundation.Crypto.Core.SecurityBound

/-!
# Bounded security judgments

Express quantitative bounds as predicates on instance families quantified over admissible
adversaries and transport them through unary and binary reductions.
-/

@[expose] public section

open scoped ENNReal

universe u v w
open Foundation.Logic

namespace AdversaryClass

/-- The same indexed judgment handles a concrete upper bound and
negligibility. Quantification is over a whole family in the fiber of F. -/
def judgment {P : CryptoGoal.{u}} (C : AdversaryClass P)
    (post : Pred (Nat → ℝ≥0∞)) : Pred (InstanceFamily P) :=
  Pred.fiberAll (AdversaryFamily P) fun F =>
    Pred.implies (C.admissible F) (Pred.pull (advantageProfile P F) post)

theorem judgment_iff {P : CryptoGoal.{u}} (C : AdversaryClass P)
    (post : Pred (Nat → ℝ≥0∞)) (F : InstanceFamily P) :
    C.judgment post F ↔ ∀ A, C.admissible F A → post (advantageProfile P F A) := Iff.rfl

/-- Reindex one target judgment along a certified map of adversaries. -/
theorem transport {P : CryptoGoal.{u}} {Q : CryptoGoal.{v}}
    {C : AdversaryClass P} {D : AdversaryClass Q}
    {F : InstanceFamily P} {G : InstanceFamily Q}
    {p q : Pred (Nat → ℝ≥0∞)}
    (f : AdversaryFamily P F → AdversaryFamily Q G)
    (admitMap : ∀ A, C.admissible F A → D.admissible G (f A))
    (post : ∀ A, q (advantageProfile Q G (f A)) → p (advantageProfile P F A))
    (h : D.judgment q G) : C.judgment p F :=
  Pred.transport f (D := C.admissible F) (E := D.admissible G)
    (P := Pred.pull (advantageProfile P F) p) (Q := Pred.pull (advantageProfile Q G) q)
    admitMap post h

/-- Branching uses the conjunction of both pullbacks. No distributional
independence or ability to discard one of the two premises is assumed. -/
theorem transport₂ {P : CryptoGoal.{u}} {Q : CryptoGoal.{v}} {R : CryptoGoal.{w}}
    {C : AdversaryClass P} {D : AdversaryClass Q} {E : AdversaryClass R}
    {F : InstanceFamily P} {G : InstanceFamily Q} {H : InstanceFamily R}
    {p q r : Pred (Nat → ℝ≥0∞)}
    (f : AdversaryFamily P F → AdversaryFamily Q G)
    (g : AdversaryFamily P F → AdversaryFamily R H)
    (left : ∀ A, C.admissible F A → D.admissible G (f A))
    (right : ∀ A, C.admissible F A → E.admissible H (g A))
    (post : ∀ A, q (advantageProfile Q G (f A)) → r (advantageProfile R H (g A)) →
      p (advantageProfile P F A))
    (h : D.judgment q G) (k : E.judgment r H) : C.judgment p F :=
  Pred.transport₂ f g (D := C.admissible F) (E := D.admissible G) (G := E.admissible H)
    (P := Pred.pull (advantageProfile P F) p) (Q := Pred.pull (advantageProfile Q G) q)
    (R := Pred.pull (advantageProfile R H) r) left right (fun A a => post A a.1 a.2) h k

end AdversaryClass

/-- A concrete bound for every admissible adversary family on `F`.
The family is quantified before the security parameter. -/
def BoundedByOnWithin (P : CryptoGoal.{u}) (C : AdversaryClass P)
    (F : InstanceFamily P) (ε : Nat → ℝ≥0∞) : Prop :=
  C.judgment (fun profile => ∀ n, profile n ≤ ε n) F

theorem boundedByOnWithin_iff (P : CryptoGoal.{u}) (C : AdversaryClass P)
    (F : InstanceFamily P) (ε : Nat → ℝ≥0∞) :
    BoundedByOnWithin P C F ε ↔
      ∀ A, C.admissible F A → ∀ n, advantageProfile P F A n ≤ ε n :=
  C.judgment_iff _ F

namespace BoundedByOn

/-- A bound for each individual adversary also bounds every admissible
adversary family. -/
theorem within {P : CryptoGoal.{u}} {F : InstanceFamily P}
    {ε : Nat → ℝ≥0∞} (h : BoundedByOn P F ε)
    (C : AdversaryClass P) : BoundedByOnWithin P C F ε := by
  intro A _ n
  exact h n (A n)

end BoundedByOn

namespace BoundedByOnWithin

theorem mono {P : CryptoGoal.{u}} {C : AdversaryClass P}
    {F : InstanceFamily P} {ε δ : Nat → ℝ≥0∞}
    (h : BoundedByOnWithin P C F ε) (hεδ : ∀ n, ε n ≤ δ n) :
    BoundedByOnWithin P C F δ := by
  intro A hA n
  exact (h A hA n).trans (hεδ n)

end BoundedByOnWithin
