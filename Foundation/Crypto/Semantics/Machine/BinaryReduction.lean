import Foundation.Crypto.Semantics.Machine.CertifiedReduction

namespace CryptoLogic

universe u v w

/-- An adversary transformation without a single-target advantage inequality. -/
structure AdversaryTransform (P Q : CryptoGoal.{u}) where
  mapInstance : ∀ {n}, P.Instance n → Q.Instance n
  reduce : ∀ {n} (I : P.Instance n), P.Adversary n I → Q.Adversary n (mapInstance I)

namespace AdversaryTransform

abbrev mapFamily {P Q} (t : AdversaryTransform P Q) (F : InstanceFamily P) : InstanceFamily Q :=
  fun n => t.mapInstance (F n)

def mapAdversaryFamily {P Q} (t : AdversaryTransform P Q) (F : InstanceFamily P)
    (A : AdversaryFamily P F) : AdversaryFamily Q (t.mapFamily F) :=
  fun n => t.reduce (F n) (A n)

section Branching

open scoped ENNReal

variable {P Q R : CryptoGoal.{u}} (l : AdversaryTransform P Q) (r : AdversaryTransform P R)
    {C : AdversaryClass P} {D : AdversaryClass Q} {E : AdversaryClass R}
    (F : InstanceFamily P) (L M : AdvantageBound)
    (left : ∀ A, C.admissible F A → D.admissible (l.mapFamily F) (l.mapAdversaryFamily F A))
    (right : ∀ A, C.admissible F A → E.admissible (r.mapFamily F) (r.mapAdversaryFamily F A))
    (bound : ∀ A n, advantageProfile P F A n ≤
      L.eval n (advantageProfile Q (l.mapFamily F) (l.mapAdversaryFamily F A) n) +
      M.eval n (advantageProfile R (r.mapFamily F) (r.mapAdversaryFamily F A) n))

include left right bound

/-- The same predicate substitution for native and heterogeneous machines. -/
theorem secure₂ (hL : L.PreservesNegligible) (hM : M.PreservesNegligible)
    (hQ : SecureOnWithin Q D (l.mapFamily F)) (hR : SecureOnWithin R E (r.mapFamily F)) :
    SecureOnWithin P C F :=
  AdversaryClass.transport₂ (C := C) (D := D) (E := E)
    (p := Negligible) (q := Negligible) (r := Negligible)
    (l.mapAdversaryFamily F) (r.mapAdversaryFamily F) left right
    (fun A h k => Negligible.mono (bound A) ((hL _ h).add (hM _ k))) hQ hR

theorem bounded₂ {ε δ}
    (hQ : BoundedByOnWithin Q D (l.mapFamily F) ε)
    (hR : BoundedByOnWithin R E (r.mapFamily F) δ) :
    BoundedByOnWithin P C F (fun n => L.eval n (ε n) + M.eval n (δ n)) :=
  AdversaryClass.transport₂ (C := C) (D := D) (E := E)
    (p := fun a => ∀ n, a n ≤ L.eval n (ε n) + M.eval n (δ n))
    (q := fun a => ∀ n, a n ≤ ε n) (r := fun a => ∀ n, a n ≤ δ n)
    (l.mapAdversaryFamily F) (r.mapAdversaryFamily F) left right
    (fun A h k n => (bound A n).trans (add_le_add (L.monotone n (h n)) (M.monotone n (k n))))
    hQ hR

end Branching

end AdversaryTransform

/-- A branch implements an adversary transformation and certifies its resources.
It deliberately does not assert that this branch alone proves security. -/
structure CertifiedTransform (X Y : SecurityObject.{u, v, w}) where
  transform : AdversaryTransform X.goal Y.goal
  compiler : Machine.ProgramCompiler
  budget : BoundedProgram → Nat → Nat
  polynomial : ∀ p, PolynomiallyBounded (budget p)
  halts : ∀ p input, Machine.HaltsWithin (compiler.run p.program) input (budget p input.length)
  realizes : ∀ F A (p : BoundedProgram), X.interface.Realizes F p.program p.budget A →
    Y.interface.Realizes (transform.mapFamily F) (compiler.run p.program) (budget p)
      (transform.mapAdversaryFamily F A)
  admissible : ∀ F A, X.adversaries.admissible F A →
    Y.adversaries.admissible (transform.mapFamily F) (transform.mapAdversaryFamily F A)

namespace CertifiedTransform

abbrev ofReduction {X Y} (r : CertifiedReduction X Y) : CertifiedTransform X Y where
  transform := ⟨r.reduction.mapInstance, r.reduction.reduce⟩
  compiler := r.compiler
  budget := r.budget
  polynomial := r.polynomial
  halts := r.halts
  realizes := r.realizes
  admissible := r.admissibility.preserves

def runBounded {X Y} (t : CertifiedTransform X Y) (p : BoundedProgram) : BoundedProgram :=
  ⟨t.compiler.run p.program, t.budget p, t.polynomial p, t.halts p⟩

def mapWitness {X Y} (t : CertifiedTransform X Y) {F A} (p : X.Witness F A) :
    Y.Witness (t.transform.mapFamily F) (t.transform.mapAdversaryFamily F A) :=
  ⟨t.runBounded p.bounded, t.realizes F A p.bounded p.realizes, t.admissible F A p.admissible⟩

def comp {X Y Z} (r : CertifiedTransform X Y) (s : CertifiedTransform Y Z) :
    CertifiedTransform X Z where
  transform := {
    mapInstance := fun I => s.transform.mapInstance (r.transform.mapInstance I)
    reduce := fun I A => s.transform.reduce (r.transform.mapInstance I) (r.transform.reduce I A) }
  compiler := .comp r.compiler s.compiler
  budget := fun p => s.budget (r.runBounded p)
  polynomial := fun p => s.polynomial (r.runBounded p)
  halts := fun p => s.halts (r.runBounded p)
  realizes := fun F A p h => s.realizes _ _ (r.runBounded p) (r.realizes F A p h)
  admissible := fun F A h => s.admissible _ _ (r.admissible F A h)

end CertifiedTransform

/-- Two independently executable branches and one joint quantitative bound.
No independence of games, random coins, or assumptions is postulated. -/
structure CertifiedBinaryReduction (X Y Z : SecurityObject.{u, v, w}) where
  left : CertifiedTransform X Y
  right : CertifiedTransform X Z
  leftLoss : AdvantageBound
  rightLoss : AdvantageBound
  leftNegligible : leftLoss.PreservesNegligible
  rightNegligible : rightLoss.PreservesNegligible
  advantage_le : ∀ F A n, advantageProfile X.goal F A n ≤
    leftLoss.eval n (advantageProfile Y.goal (left.transform.mapFamily F)
      (left.transform.mapAdversaryFamily F A) n) +
    rightLoss.eval n (advantageProfile Z.goal (right.transform.mapFamily F)
      (right.transform.mapAdversaryFamily F A) n)

namespace CertifiedBinaryReduction

theorem secure {X Y Z} (r : CertifiedBinaryReduction X Y Z) (F : InstanceFamily X.goal)
    (hY : Y.Secure (r.left.transform.mapFamily F))
    (hZ : Z.Secure (r.right.transform.mapFamily F)) : X.Secure F :=
  r.left.transform.secure₂ r.right.transform (C := X.adversaries) (D := Y.adversaries)
    (E := Z.adversaries) F r.leftLoss r.rightLoss (r.left.admissible F) (r.right.admissible F)
    (r.advantage_le F) r.leftNegligible r.rightNegligible hY hZ

theorem bounded {X Y Z} (r : CertifiedBinaryReduction X Y Z) (F : InstanceFamily X.goal)
    {ε δ}
    (hY : BoundedByOnWithin Y.goal Y.adversaries (r.left.transform.mapFamily F) ε)
    (hZ : BoundedByOnWithin Z.goal Z.adversaries (r.right.transform.mapFamily F) δ) :
    BoundedByOnWithin X.goal X.adversaries F
      (fun n => r.leftLoss.eval n (ε n) + r.rightLoss.eval n (δ n)) :=
  r.left.transform.bounded₂ r.right.transform (C := X.adversaries) (D := Y.adversaries)
    (E := Z.adversaries) F r.leftLoss r.rightLoss (r.left.admissible F) (r.right.admissible F)
    (r.advantage_le F) hY hZ

end CertifiedBinaryReduction
end CryptoLogic
