module

public import Foundation.Crypto.Compile
public import Foundation.Logic.Polygraph.Interpretation

/-!
# Cryptographic proofs as diagrams

Pure logical diagrams over the existing cryptographic rule presentation. Code extraction does
not require a security signature or interpretation.
-/

@[expose] public section

namespace Crypto

universe a b p

/-- A single-output proof diagram with explicit wiring and composition. -/
abbrev Diagram {K : CodeSystem} {L : Crypto.Language.{a, b} K}
    {P : Crypto.Params.{a, b, p} L} (Γ : Crypto.Context P)
    (X : L.Object) (F : P.Family X) :=
  Foundation.Logic.Polygraph.Diagram (Crypto.presentation P) Γ
    (Foundation.Logic.Context.singleton ⟨X, F⟩)

namespace Diagram

variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Crypto.Params.{a, b, p} L} {Γ : Crypto.Context P}

/-- Recover the derivation of the diagram's single output. -/
def toProof {X F} (d : Diagram Γ X F) : Crypto.Proof Γ X F :=
  d.toDerivation

/-- A diagram determines a morphism in the same category as ordinary proofs. -/
def cell {X F} (d : Diagram Γ X F) : Crypto.Arrow Γ X F :=
  Foundation.Logic.Polygraph.Cell.ofDiagram d

theorem cell_eq_arrow {X F} (d : Diagram Γ X F) :
    cell d = (toProof d).arrow := by
  apply Foundation.Logic.Polygraph.Cell.ext
  rw [Foundation.Logic.Derivation.forest_arrow]
  funext i
  rw [Fin.eq_zero i]
  rfl

/-- Draw a proof as a diagram with one output and the same ordered inputs. -/
def ofProof {X F} (d : Crypto.Proof Γ X F) : Diagram Γ X F :=
  Foundation.Logic.Polygraph.Diagram.ofDerivation d

@[simp] theorem toProof_ofProof {X F} (d : Crypto.Proof Γ X F) :
    toProof (ofProof d) = d :=
  Foundation.Logic.Polygraph.Diagram.toDerivation_ofDerivation d

/-- Select an assumption with the same bounds and judgment check as `Proof.hyp`. -/
@[simp] def hyp {X} {F : P.Family X} (i : Nat)
    (bound : i < Γ.length := by exact of_decide_eq_true rfl)
    (claim : Γ.claim ⟨i, bound⟩ = ⟨X, F⟩ := by rfl) : Diagram Γ X F :=
  ofProof (.hyp i bound claim)

/-- Attach a unary route to the output of a diagram. -/
def unary {X Y} {F : P.Family X} (r : Crypto.Route L X Y)
    (child : Diagram Γ Y (P.unary r F)) : Diagram Γ X F :=
  .seq child (.generator (T := Crypto.presentation P) (Crypto.Rule.transport r F))

/-- Attach a single registered unary rule to the output of a diagram. -/
def step {X Y} {F : P.Family X} (e : L.Unary X Y)
    (child : Diagram Γ Y (P.unary (.primitive e) F)) : Diagram Γ X F :=
  unary (.primitive e) child

/-- Use the two diagrams as ordered premises of a binary rule over a common context. -/
def binary {X Y Z} {F : P.Family X} (e : L.Binary X Y Z)
    (left : Diagram Γ Y (P.left e F)) (right : Diagram Γ Z (P.right e F)) :
    Diagram Γ X F :=
  .seq (.tuple (Δ := (Crypto.presentation P).ruleContext (Crypto.Rule.binary e F))
    (Fin.cases left (fun _ => right)))
    (.generator (T := Crypto.presentation P) (Crypto.Rule.binary e F))

@[simp] theorem toProof_unary {X Y} {F : P.Family X} (r : Route L X Y)
    (child : Diagram Γ Y (P.unary r F)) :
    toProof (unary r child) = Proof.unary r (toProof child) := by
  apply congrArg (Foundation.Logic.Derivation.apply (T := presentation P) (Γ := Γ)
    (Rule.transport r F))
  funext i
  rw [Fin.eq_zero i]
  rfl

@[simp] theorem toProof_step {X Y} {F : P.Family X} (e : L.Unary X Y)
    (child : Diagram Γ Y (P.unary (.primitive e) F)) :
    toProof (step e child) = Proof.step e (toProof child) :=
  toProof_unary (.primitive e) child

@[simp] theorem toProof_binary {X Y Z} {F : P.Family X} (e : L.Binary X Y Z)
    (left : Diagram Γ Y (P.left e F)) (right : Diagram Γ Z (P.right e F)) :
    toProof (binary e left right) = Proof.binary e (toProof left) (toProof right) := by
  apply congrArg (Foundation.Logic.Derivation.apply (T := presentation P) (Γ := Γ)
    (Rule.binary e F))
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Compile the diagram's sole output to a branching plan. -/
def plan {X F} (d : Diagram Γ X F) :=
  (Crypto.compile P).map (cell d) (0 : Fin 1)

theorem plan_eq {X F} (d : Diagram Γ X F) :
    plan d = Crypto.Proof.plan (toProof d) := rfl

/-- Run the recovered proof on the supplied code, retaining hypothesis indices. -/
def run {X F} (d : Diagram Γ X F) (code : K.Code (L.machine X)) :=
  Crypto.Proof.run (toProof d) code

/-- Replace each input by a diagram proving its claim in the new context. -/
def substitute {Δ : Crypto.Context P} {X F} (d : Diagram Γ X F)
    (replacement : ∀ i, Diagram Δ (Γ.claim i).object (Γ.claim i).family) :
    Diagram Δ X F :=
  Foundation.Logic.Polygraph.Diagram.substitute d (fun i => toProof (replacement i))

@[simp] theorem toProof_substitute {Δ : Crypto.Context P} {X F}
    (d : Diagram Γ X F)
    (replacement : ∀ i, Diagram Δ (Γ.claim i).object (Γ.claim i).family) :
    toProof (substitute d replacement) =
      (toProof d).substitute (fun i => toProof (replacement i)) :=
  Foundation.Logic.Polygraph.Diagram.toForest_substitute d _ 0

theorem plan_substitute {Δ : Crypto.Context P} {X F}
    (d : Diagram Γ X F)
    (replacement : ∀ i, Diagram Δ (Γ.claim i).object (Γ.claim i).family) :
    plan (substitute d replacement) = (plan d).substitute (fun i => plan (replacement i)) := by
  simp only [plan_eq, toProof_substitute]
  exact Crypto.Proof.plan_substitute _ _

@[simp] theorem run_ofProof {X F} (d : Crypto.Proof Γ X F)
    (code : K.Code (L.machine X)) :
    run (ofProof d) code = Crypto.Proof.run d code := by
  simp [run]

end Diagram
end Crypto
