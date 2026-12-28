module

public import Foundation.Crypto.Code
public import Foundation.Crypto.Semantics.Security.Transform

/-!
# Execution contracts and certified reductions

Machine-independent execution certificates. Executable code and compiler syntax are countable
finite data. Runtime/resource evidence is separate and may depend on the protocol and public
instance family. No execution cost is assigned by this interface: concrete adapters must supply
real certificates.
-/

@[expose] public section

open Crypto (CodeSystem Compiler)

namespace CryptoLogic.General

universe u v

/-- Resources are analysis data. `ExecutesWithin` must express the concrete
backend's stopping and resource guarantees; `Realizes` its semantic equality.
Separating them prevents an abstract code generator from inventing a bound. -/
structure ExecutionInterface (K : CodeSystem) (m : K.Machine) (P : CryptoGoal.{u}) where
  /-- Resource certificates for programs on this machine. -/
  Resources : Type v
  /-- The program respects the specified resource certificate on the instance family. -/
  ExecutesWithin : InstanceFamily P → K.Code m → Resources → Prop
  /-- The program with this resource certificate implements the given adversary family. -/
  Realizes : ∀ F, AdversaryFamily P F → K.Code m → Resources → Prop

-- The goal and its execution resources have independent universes.
set_option linter.checkUnivs false in
/--
A security goal equipped with a machine execution contract and a representation of each
admissible adversary family.
-/
structure SecurityObject (K : CodeSystem) (m : K.Machine) where
  /-- The advantage experiment attached to this machine. -/
  goal : CryptoGoal.{u}
  /-- The relation between programs, resources and adversary families. -/
  execution : ExecutionInterface.{u, v} K m goal
  /-- The class of adversaries considered in the security statement. -/
  adversaries : AdversaryClass goal
  /-- Every admissible adversary has a program that meets the execution contract. -/
  represented : ∀ F A, adversaries.admissible F A →
    ∃ code resources, execution.ExecutesWithin F code resources ∧
      execution.Realizes F A code resources

namespace SecurityObject

variable {K : CodeSystem} {m : K.Machine}

/--
Code and resource data certifying that the given adversary family is realized within the
execution contract.
-/
structure Witness (X : SecurityObject.{u, v} K m)
    (F : InstanceFamily X.goal) (A : AdversaryFamily X.goal F) where
  /-- A program implementing the adversary. -/
  code : K.Code m
  /-- The resource certificate for this particular program. -/
  resources : X.execution.Resources
  /-- The program satisfies its resource certificate. -/
  executes : X.execution.ExecutesWithin F code resources
  /-- The program realizes the given adversary family. -/
  realizes : X.execution.Realizes F A code resources
  /-- The adversary belongs to the class for this security object. -/
  admissible : X.adversaries.admissible F A

theorem witness_nonempty (X : SecurityObject.{u, v} K m) (F A)
    (h : X.adversaries.admissible F A) : Nonempty (X.Witness F A) := by
  obtain ⟨code, resources, hExec, hReal⟩ := X.represented F A h
  exact ⟨⟨code, resources, hExec, hReal, h⟩⟩

/-- Every admissible adversary family has negligible advantage on `F`. -/
def Secure (X : SecurityObject.{u, v} K m) (F : InstanceFamily X.goal) : Prop :=
  SecureOnWithin X.goal X.adversaries F

open scoped ENNReal

/-- A common advantage bound inside the object's certified resource class. -/
def Bounded (X : SecurityObject.{u, v} K m) (F : InstanceFamily X.goal)
    (ε : Nat → ℝ≥0∞) : Prop := BoundedByOnWithin X.goal X.adversaries F ε

/-- Retain the security goal and its admissibility predicate. -/
def problem (X : SecurityObject.{u, v} K m) : Problem := ⟨X.goal, X.adversaries⟩

end SecurityObject

/-- A typed compiler and evidence for precisely its emitted code. -/
structure CertifiedTransform {K : CodeSystem} {m n : K.Machine}
    (X : SecurityObject.{u, v} K m) (Y : SecurityObject.{u, v} K n) where
  /-- The map on public instances and adversaries. -/
  transform : CryptoLogic.AdversaryTransform X.goal Y.goal
  /-- The code transformation implementing the adversary map. -/
  compiler : Compiler K m n
  /-- Transfer an execution witness along the transformation. -/
  mapWitness : ∀ F A, X.Witness F A →
    Y.Witness (transform.mapFamily F) (transform.mapAdversaryFamily F A)
  /-- The transferred witness uses exactly the code produced by the compiler. -/
  code_eq : ∀ F A W, (mapWitness F A W).code = compiler.run W.code

namespace CertifiedTransform

variable {K : CodeSystem} {m n k : K.Machine}
  {X : SecurityObject.{u, v} K m} {Y : SecurityObject.{u, v} K n}
  {Z : SecurityObject.{u, v} K k}

/-- Leave the instance, adversary and execution witness unchanged. -/
def id (X : SecurityObject.{u, v} K m) : CertifiedTransform X X where
  transform := ⟨fun I => I, fun _ A => A⟩
  compiler := .identity m
  mapWitness := fun _ _ W => W
  code_eq := by intros; rfl

/-- Apply the first certified transformation and then the second, composing their compilers. -/
def comp (first : CertifiedTransform X Y) (second : CertifiedTransform Y Z) :
    CertifiedTransform X Z where
  transform := ⟨fun I => second.transform.mapInstance (first.transform.mapInstance I),
    fun I A => second.transform.reduce (first.transform.mapInstance I) (first.transform.reduce I A)⟩
  compiler := .comp first.compiler second.compiler
  mapWitness := fun F A W => second.mapWitness _ _ (first.mapWitness F A W)
  code_eq := fun F A W =>
    (second.code_eq _ _ (first.mapWitness F A W)).trans
      (congrArg second.compiler.run (first.code_eq F A W))

theorem admissible (T : CertifiedTransform X Y) (F A)
    (h : X.adversaries.admissible F A) :
    Y.adversaries.admissible (T.transform.mapFamily F) (T.transform.mapAdversaryFamily F A) := by
  obtain ⟨W⟩ := X.witness_nonempty F A h
  exact (T.mapWitness F A W).admissible

theorem compiler_executes (T : CertifiedTransform X Y) (F A) (W : X.Witness F A) :
    Y.execution.ExecutesWithin (T.transform.mapFamily F) (T.compiler.run W.code)
      (T.mapWitness F A W).resources := by
  rw [← T.code_eq]
  exact (T.mapWitness F A W).executes

theorem compiler_realizes (T : CertifiedTransform X Y) (F A) (W : X.Witness F A) :
    Y.execution.Realizes (T.transform.mapFamily F) (T.transform.mapAdversaryFamily F A)
      (T.compiler.run W.code) (T.mapWitness F A W).resources := by
  rw [← T.code_eq]
  exact (T.mapWitness F A W).realizes

end CertifiedTransform

/--
A quantitative reduction with a compiler, a matching map on execution witnesses and a loss that
preserves negligibility.
-/
structure CertifiedReduction {K : CodeSystem} {m n : K.Machine}
    (X : SecurityObject.{u, v} K m) (Y : SecurityObject.{u, v} K n) where
  /-- The reduction on instances and adversaries, with its advantage bound. -/
  reduction : Reduction X.goal Y.goal
  /-- The program compiler implementing this reduction. -/
  compiler : Compiler K m n
  /-- Transfer an execution witness to the reduced adversary. -/
  mapWitness : ∀ F A, X.Witness F A →
    Y.Witness (reduction.mapFamily F) (reduction.mapAdversaryFamily F A)
  /-- The mapped witness carries the compiled source program. -/
  code_eq : ∀ F A W, (mapWitness F A W).code = compiler.run W.code
  /-- The reduction sends negligible bounds to negligible bounds. -/
  negligible : reduction.loss.PreservesNegligible

namespace CertifiedReduction

variable {K : CodeSystem} {m n k : K.Machine}
  {X : SecurityObject.{u, v} K m} {Y : SecurityObject.{u, v} K n}
  {Z : SecurityObject.{u, v} K k}

/-- Retain the underlying transformation and its execution certificate. -/
def toTransform (T : CertifiedReduction X Y) : CertifiedTransform X Y where
  transform := ⟨T.reduction.mapInstance, T.reduction.reduce⟩
  compiler := T.compiler
  mapWitness := T.mapWitness
  code_eq := T.code_eq

/-- The identity reduction with unchanged code and advantage. -/
def id (X : SecurityObject.{u, v} K m) : CertifiedReduction X X where
  reduction := Reduction.id X.goal
  compiler := .identity m
  mapWitness := fun _ _ W => W
  code_eq := by intros; rfl
  negligible := AdvantageBound.id_preservesNegligible

/-- Chain the compilers and witness maps and compose the corresponding loss bounds. -/
def comp (first : CertifiedReduction X Y) (second : CertifiedReduction Y Z) :
    CertifiedReduction X Z where
  reduction := first.reduction.comp second.reduction
  compiler := .comp first.compiler second.compiler
  mapWitness := fun F A W => second.mapWitness _ _ (first.mapWitness F A W)
  code_eq := fun F A W =>
    (second.code_eq _ _ (first.mapWitness F A W)).trans
      (congrArg second.compiler.run (first.code_eq F A W))
  negligible := AdvantageBound.comp_preservesNegligible _ _ first.negligible second.negligible

/-- The map on represented witnesses justifies the arrow of problems. -/
def asHom (T : CertifiedReduction X Y) : Problem.Hom X.problem Y.problem :=
  ⟨T.reduction, ⟨T.toTransform.admissible⟩, T.negligible⟩

theorem secure (T : CertifiedReduction X Y) (F) (h : Y.Secure (T.reduction.mapFamily F)) :
    X.Secure F :=
  Problem.secure_pull (X := X.problem) (Y := Y.problem) T.asHom F h

theorem bounded (T : CertifiedReduction X Y) (F ε)
    (h : Y.Bounded (T.reduction.mapFamily F) ε) :
    X.Bounded F (fun n => T.reduction.loss.eval n (ε n)) :=
  Problem.bounded_pull (X := X.problem) (Y := Y.problem) T.asHom ε F h

end CertifiedReduction

/--
Two certified transformations bounding the source advantage by the sum of their respective
losses.
-/
structure CertifiedBinaryReduction {K : CodeSystem} {m n k : K.Machine}
    (X : SecurityObject.{u, v} K m) (Y : SecurityObject.{u, v} K n)
    (Z : SecurityObject.{u, v} K k) where
  /-- The certified transformation for the first premise. -/
  left : CertifiedTransform X Y
  /-- The certified transformation for the second premise. -/
  right : CertifiedTransform X Z
  /-- Transform a bound on the advantage at the first premise. -/
  leftLoss : AdvantageBound
  /-- Transform a bound on the advantage at the second premise. -/
  rightLoss : AdvantageBound
  /-- The first bound transformation preserves negligibility. -/
  leftNegligible : leftLoss.PreservesNegligible
  /-- The second bound transformation preserves negligibility. -/
  rightNegligible : rightLoss.PreservesNegligible
  /-- The sum of the two transformed advantages bounds the conclusion advantage. -/
  advantage_le : ∀ F A n, advantageProfile X.goal F A n ≤
    leftLoss.eval n (advantageProfile Y.goal (left.transform.mapFamily F)
      (left.transform.mapAdversaryFamily F A) n) +
    rightLoss.eval n (advantageProfile Z.goal (right.transform.mapFamily F)
      (right.transform.mapAdversaryFamily F A) n)

namespace CertifiedBinaryReduction

variable {K : CodeSystem} {m n k : K.Machine}
  {X : SecurityObject.{u, v} K m} {Y : SecurityObject.{u, v} K n}
  {Z : SecurityObject.{u, v} K k}

theorem secure (T : CertifiedBinaryReduction X Y Z) (F)
    (hY : Y.Secure (T.left.transform.mapFamily F))
    (hZ : Z.Secure (T.right.transform.mapFamily F)) : X.Secure F :=
  T.left.transform.secure₂ T.right.transform (C := X.adversaries) (D := Y.adversaries)
    (E := Z.adversaries) F T.leftLoss T.rightLoss (T.left.admissible F) (T.right.admissible F)
    (T.advantage_le F) T.leftNegligible T.rightNegligible hY hZ

theorem bounded (T : CertifiedBinaryReduction X Y Z) (F ε δ)
    (hY : Y.Bounded (T.left.transform.mapFamily F) ε)
    (hZ : Z.Bounded (T.right.transform.mapFamily F) δ) :
    X.Bounded F (fun n => T.leftLoss.eval n (ε n) + T.rightLoss.eval n (δ n)) :=
  T.left.transform.bounded₂ T.right.transform (C := X.adversaries) (D := Y.adversaries)
    (E := Z.adversaries) F T.leftLoss T.rightLoss (T.left.admissible F) (T.right.admissible F)
    (T.advantage_le F) hY hZ

end CertifiedBinaryReduction
end CryptoLogic.General
