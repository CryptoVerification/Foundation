import Foundation.Crypto.Semantics.Oracle.WholeAttack

/-! Whole-program realization for arbitrary goal families. The goal may
have different request, response, result and state types at each parameter.
The runtime supplies its own execution and realization predicates. A single
interactive code must satisfy both for the entire family. -/
namespace CryptoOracle

open scoped ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false

/-- The default class admits exactly those families implemented by a single
code satisfying both predicates. The last two fields allow a pre-existing
presentation of exactly the same class, with an equivalence proof. -/
structure WholeRuntime (P : CryptoGoal.{u}) where
  ExecutesWithin : InstanceFamily P → Interactive.Code → Prop
  Realizes : ∀ F, AdversaryFamily P F → Interactive.Code → Prop
  adversaries : AdversaryClass P :=
    ⟨fun F A => ∃ code, ExecutesWithin F code ∧ Realizes F A code⟩
  admissible_iff : ∀ F A, adversaries.admissible F A ↔
    ∃ code, ExecutesWithin F code ∧ Realizes F A code := by intro F A; rfl

namespace WholeRuntime

variable {P : CryptoGoal.{u}} {Q : CryptoGoal.{v}} {S : CryptoGoal.{w}}

structure Witness (X : WholeRuntime P) (F : InstanceFamily P) (A : AdversaryFamily P F) where
  code : Interactive.Code
  executes : X.ExecutesWithin F code
  realizes : X.Realizes F A code

theorem Witness.admissible {X : WholeRuntime P} {F A} (W : X.Witness F A) :
    X.adversaries.admissible F A :=
  (X.admissible_iff F A).mpr ⟨W.code, W.executes, W.realizes⟩

theorem admissible_iff_nonempty (X : WholeRuntime P) (F A) :
    X.adversaries.admissible F A ↔ Nonempty (X.Witness F A) := by
  constructor
  · intro h
    obtain ⟨code, he, hr⟩ := (X.admissible_iff F A).mp h
    exact ⟨⟨code, he, hr⟩⟩
  · rintro ⟨W⟩
    exact W.admissible

/-- Direct construction when no legacy admissibility predicate is needed. -/
def ofPredicates (exec : InstanceFamily P → Interactive.Code → Prop)
    (realizes : ∀ F, AdversaryFamily P F → Interactive.Code → Prop) : WholeRuntime P where
  ExecutesWithin := exec
  Realizes := realizes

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
  intro F A h
  obtain ⟨W⟩ := (X.admissible_iff_nonempty F A).mp h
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

theorem comp_emitted (U : WholeReduction s Y Z) (F A) (W : X.Witness F A) :
    ((T.comp U).mapWitness F A W).code = U.compiler.run (T.compiler.run W.code) :=
  (T.comp U).code_eq F A W

end WholeReduction
end WholeRuntime

section Protocol

variable {Request Response State RightState : Type u}
  {Request' Response' State' RightState' : Type v}
  {Request'' Response'' State'' RightState'' : Type w}
  {P : Protocol Request Response State RightState}
  {Q : Protocol Request' Response' State' RightState'}
  {S : Protocol Request'' Response'' State'' RightState''}

/-- Preserve both worlds' time and trace bounds, the original encoded
outcome law, and the original admissibility predicate definitionally. -/
noncomputable def WholeInterface.runtime (J : WholeInterface P)
    (time queries : Nat → Nat) : WholeRuntime (goal P) where
  ExecutesWithin F code :=
    (∀ n right, Interactive.HaltsWithin code
      (J.bitOracle (WholeInterface.world P n (F n) right))
      (Interactive.Configuration.initial
        (WholeInterface.initialState P n (F n) right) (J.input n (F n))) (time n)) ∧
    (∀ n right finish, finish ∈ (J.execution code n (F n) right (time n)).support →
      finish.reverseTrace.length ≤ queries n)
  Realizes F A code := ∀ n right,
    (J.execution code n (F n) right (time n)).map Interactive.observe =
      ((A n).run (WholeInterface.world P n (F n) right)
        (WholeInterface.initialState P n (F n) right)).map J.encodeOutcome
  adversaries := wholeClass J time queries
  admissible_iff F A := by
    constructor
    · rintro ⟨W⟩
      exact ⟨W.code, ⟨W.halts, W.queries⟩, W.realizes⟩
    · rintro ⟨code, ⟨halts, calls⟩, realizes⟩
      exact ⟨⟨code, halts, calls, realizes⟩⟩

variable {JP : WholeInterface P} {JQ : WholeInterface Q} {JS : WholeInterface S}
  {sourceTime sourceQueries targetTime targetQueries finalTime finalQueries : Nat → Nat}
  {r : Reduction (goal P) (goal Q)} {s : Reduction (goal Q) (goal S)}
  {F : InstanceFamily (goal P)} {A : AdversaryFamily (goal P) F}

def WholeWitness.toRuntime (W : WholeWitness JP sourceTime sourceQueries F A) :
    (JP.runtime sourceTime sourceQueries).Witness F A :=
  ⟨W.code, ⟨W.halts, W.queries⟩, W.realizes⟩

def WholeWitness.ofRuntime (W : (JP.runtime sourceTime sourceQueries).Witness F A) :
    WholeWitness JP sourceTime sourceQueries F A :=
  ⟨W.code, W.executes.1, W.executes.2, W.realizes⟩

def WholeWitness.runtimeEquiv :
    WholeWitness JP sourceTime sourceQueries F A ≃ (JP.runtime sourceTime sourceQueries).Witness F A :=
  ⟨WholeWitness.toRuntime, WholeWitness.ofRuntime, fun _ => rfl, fun _ => rfl⟩

namespace WholeReduction

variable (T : WholeReduction P Q r JP JQ sourceTime sourceQueries targetTime targetQueries)

noncomputable def toRuntime : WholeRuntime.WholeReduction r (JP.runtime sourceTime sourceQueries)
    (JQ.runtime targetTime targetQueries) where
  compiler := T.compiler
  mapWitness F A W := (T.mapWitness F A (WholeWitness.ofRuntime W)).toRuntime
  code_eq F A W := T.code_eq F A (WholeWitness.ofRuntime W)

noncomputable def ofRuntime (U : WholeRuntime.WholeReduction r (JP.runtime sourceTime sourceQueries)
    (JQ.runtime targetTime targetQueries)) :
    WholeReduction P Q r JP JQ sourceTime sourceQueries targetTime targetQueries where
  compiler := U.compiler
  mapWitness F A W := WholeWitness.ofRuntime (U.mapWitness F A W.toRuntime)
  code_eq F A W := U.code_eq F A W.toRuntime

noncomputable def runtimeEquiv :
    WholeReduction P Q r JP JQ sourceTime sourceQueries targetTime targetQueries ≃
      WholeRuntime.WholeReduction r (JP.runtime sourceTime sourceQueries)
        (JQ.runtime targetTime targetQueries) :=
  ⟨toRuntime, ofRuntime, fun _ => rfl, fun _ => rfl⟩

theorem toRuntime_mapWitness (F A) (W : WholeWitness JP sourceTime sourceQueries F A) :
    T.toRuntime.mapWitness F A W.toRuntime = (T.mapWitness F A W).toRuntime := rfl

theorem toRuntime_id (J : WholeInterface P) (time queries : Nat → Nat) :
    (WholeReduction.id J time queries).toRuntime =
      WholeRuntime.WholeReduction.id (J.runtime time queries) := rfl

theorem toRuntime_comp (U : WholeReduction Q S s JQ JS targetTime targetQueries finalTime finalQueries) :
    (T.comp U).toRuntime = T.toRuntime.comp U.toRuntime := rfl

end WholeReduction
end Protocol
end CryptoOracle
