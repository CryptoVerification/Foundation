module

public import Foundation.Crypto.Semantics.Security.Reduction
public import Foundation.Oracle.InteractiveMachine

/-!
# Whole-program realization of oracle interactions

Whole-program realization for arbitrary goal families. The goal may
have different request, response, result and state types at each parameter.
The runtime supplies its own execution and realization predicates. A single
interactive code must satisfy both for the entire family.
-/

@[expose] public section

namespace CryptoOracle

open scoped ENNReal
universe u v w

/-- One execution contract and one observation law determine a runtime.
The admissible families are derived from their common witnesses. -/
structure WholeRuntime (P : CryptoGoal.{u}) where
  ExecutesWithin : InstanceFamily P → Interactive.Code → Prop
  Realizes : ∀ F, AdversaryFamily P F → Interactive.Code → Prop

namespace WholeRuntime

variable {P : CryptoGoal.{u}} {Q : CryptoGoal.{v}} {S : CryptoGoal.{w}}

structure Witness (X : WholeRuntime P) (F : InstanceFamily P) (A : AdversaryFamily P F) where
  code : Interactive.Code
  executes : X.ExecutesWithin F code
  realizes : X.Realizes F A code

/-- The code in a witness is fixed for the entire family. -/
def adversaries (X : WholeRuntime P) : AdversaryClass P where
  admissible F A := Nonempty (X.Witness F A)

theorem Witness.admissible {X : WholeRuntime P} {F A} (W : X.Witness F A) :
    X.adversaries.admissible F A := ⟨W⟩

theorem admissible_iff_nonempty (X : WholeRuntime P) (F A) :
    X.adversaries.admissible F A ↔ Nonempty (X.Witness F A) := Iff.rfl

/-- Only the finite compiler receives the original code. The proof must
certify its very output, including the target runtime's resource contract. -/
structure WholeReduction (r : Reduction P Q) (X : WholeRuntime P) (Y : WholeRuntime Q) where
  compiler : Interactive.Compiler
  mapWitness : ∀ F A, X.Witness F A →
    Y.Witness (r.mapFamily F) (r.mapAdversaryFamily F A)
  code_eq : ∀ F A W, (mapWitness F A W).code = compiler.run W.code

namespace WholeReduction

variable {r : Reduction P Q} {s : Reduction Q S}
  {X : WholeRuntime P} {Y : WholeRuntime Q} {Z : WholeRuntime S} (T : WholeReduction r X Y)

theorem compiler_executes (F A) (W : X.Witness F A) :
    Y.ExecutesWithin (r.mapFamily F) (T.compiler.run W.code) := by
  rw [← T.code_eq F A W]
  exact (T.mapWitness F A W).executes

theorem realizes_emitted (F A) (W : X.Witness F A) :
    Y.Realizes (r.mapFamily F) (r.mapAdversaryFamily F A) (T.compiler.run W.code) := by
  rw [← T.code_eq F A W]
  exact (T.mapWitness F A W).realizes

include T in
theorem preserves : r.PreservesAdmissibility X.adversaries Y.adversaries := by
  constructor
  rintro F A ⟨W⟩
  exact (T.mapWitness F A W).admissible

include T in
theorem bounded (F : InstanceFamily P) {ε : Nat → ℝ≥0∞}
    (h : BoundedByOnWithin Q Y.adversaries (r.mapFamily F) ε) :
    BoundedByOnWithin P X.adversaries F (fun i => r.loss.eval i (ε i)) :=
  r.boundedOnWithin F T.preserves h

include T in
theorem secure (F : InstanceFamily P) (hLoss : r.loss.PreservesNegligible)
    (h : SecureOnWithin Q Y.adversaries (r.mapFamily F)) :
    SecureOnWithin P X.adversaries F :=
  r.secureOnWithin _ _ F T.preserves hLoss h

def id (X : WholeRuntime P) : WholeReduction (Reduction.id P) X X where
  compiler := .identity
  mapWitness _ _ W := W
  code_eq _ _ _ := rfl

def comp (U : WholeReduction s Y Z) : WholeReduction (r.comp s) X Z where
  compiler := .comp T.compiler U.compiler
  mapWitness F A W := U.mapWitness (r.mapFamily F) (r.mapAdversaryFamily F A)
    (T.mapWitness F A W)
  code_eq F A W := by rw [U.code_eq, T.code_eq]; rfl

@[simp] theorem id_mapWitness (F A) (W : X.Witness F A) :
    (id X).mapWitness F A W = W := rfl

theorem comp_mapWitness (U : WholeReduction s Y Z) (F A) (W : X.Witness F A) :
    (T.comp U).mapWitness F A W =
      U.mapWitness (r.mapFamily F) (r.mapAdversaryFamily F A) (T.mapWitness F A W) := rfl

theorem comp_emitted (U : WholeReduction s Y Z) (F A) (W : X.Witness F A) :
    ((T.comp U).mapWitness F A W).code = U.compiler.run (T.compiler.run W.code) :=
  (T.comp U).code_eq F A W

end WholeReduction
end WholeRuntime

end CryptoOracle
