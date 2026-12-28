module

public import Foundation.Crypto.Language
public import Foundation.Crypto.Plan
public import Foundation.Logic.Category

/-!
# Proofs with public parameters

The cryptographic rule language as a finite-arity presentation. Public parameter types and their
pullbacks are opaque data here: this module does not take a security signature, evaluate a
reduction, or assert security.
-/

@[expose] public section

namespace Crypto

universe a b p

/-- Public data attached to a goal, with one pullback for each rule input. -/
structure Params {K : CodeSystem} (L : Language.{a, b} K) where
  /-- Public parameters available at each object of the language. -/
  Family : L.Object → Type p
  /-- Transport the conclusion parameters along a unary route. -/
  unary : ∀ {X Y}, Route L X Y → Family X → Family Y
  /-- Compute parameters for the first premise of a binary rule. -/
  left : ∀ {X Y Z}, L.Binary X Y Z → Family X → Family Y
  /-- Compute parameters for the second premise of a binary rule. -/
  right : ∀ {X Y Z}, L.Binary X Y Z → Family X → Family Z

/-- Use when the proof has no varying public parameters. -/
abbrev Params.unit {K : CodeSystem} (L : Language.{a, b} K) : Params L where
  Family := fun _ => Unit
  unary := fun _ _ => ()
  left := fun _ _ => ()
  right := fun _ _ => ()

/-- A goal in the language paired with its public parameter. -/
structure Claim {K : CodeSystem} {L : Language.{a, b} K} (P : Params.{a, b, p} L) where
  /-- The goal to be proved. -/
  object : L.Object
  /-- The parameter value at which the goal is asserted. -/
  family : P.Family object

/-- A unary route or binary inference instantiated at the conclusion's public parameter. -/
inductive Rule {K : CodeSystem} {L : Language.{a, b} K} (P : Params.{a, b, p} L) where
  /-- Instantiate a route with the parameters at its starting object. -/
  | transport {X Y} (r : Route L X Y) (F : P.Family X)
  /-- Instantiate both branches of a binary rule with the same conclusion parameters. -/
  | binary {X Y Z} (e : L.Binary X Y Z) (F : P.Family X)

/-- Present cryptographic rules as finite-arity inferences on claims. -/
abbrev presentation {K : CodeSystem} {L : Language.{a, b} K} (P : Params.{a, b, p} L) :
    Foundation.Logic.Presentation where
  Judgment := Claim P
  Rule := Rule P
  arity := fun rule => match rule with
    | .transport _ _ => 1
    | .binary _ _ => 2
  premise := fun rule => match rule with
    | .transport r F => fun _ => ⟨_, P.unary r F⟩
    | .binary e F => Fin.cases ⟨_, P.left e F⟩ (fun _ => ⟨_, P.right e F⟩)
  conclusion := fun rule => match rule with
    | .transport (X := X) _ F => ⟨X, F⟩
    | .binary (X := X) _ F => ⟨X, F⟩

/-- An ordered list of hypotheses indexed by position, allowing repeated claims. -/
abbrev Context {K : CodeSystem} {L : Language.{a, b} K} (P : Params.{a, b, p} L) :=
  Foundation.Logic.Context (presentation P)

namespace Context

variable {K : CodeSystem} {L : Language.{a, b} K} {P : Params.{a, b, p} L}

/-- A single assumption. -/
abbrev one (A : Claim P) : Context P := Foundation.Logic.Context.singleton A

/-- Two ordered assumptions. Equal claims still occupy distinct positions. -/
abbrev two (A B : Claim P) : Context P :=
  ⟨2, Fin.cases A (fun _ => B)⟩

/-- Repeated copies have different positions but the same judgment. -/
abbrev copies (n : Nat) (A : Claim P) : Context P := ⟨n, fun _ => A⟩

open CategoryTheory in
/-- Use a single assumption at each of `n` positions in a context. -/
def diagonal (A : Claim P) (n : Nat) : one A ⟶ copies n A :=
  Foundation.Logic.Polygraph.Cell.ofForest (fun _ => .hypothesis 0)

end Context

/-- A derivation of goal `X` with public data `F`. The context fixes the language. -/
abbrev Proof {K : CodeSystem} {L : Language.{a, b} K} {P : Params.{a, b, p} L}
    (Γ : Context P) (X : L.Object) (F : P.Family X) :=
  Foundation.Logic.Derivation (presentation P) Γ ⟨X, F⟩

namespace Proof

variable {K : CodeSystem} {L : Language.{a, b} K} {P : Params.{a, b, p} L}
  {Γ Δ : Context P}

/-- Read an assumption by its zero-based position. Checking the bound on
`Nat` prevents an out-of-range literal from wrapping around in `Fin`. -/
def hyp {X} {F : P.Family X} (i : Nat)
    (bound : i < Γ.length := by exact of_decide_eq_true rfl)
    (claim : Γ.claim ⟨i, bound⟩ = ⟨X, F⟩ := by rfl) : Proof Γ X F :=
  Eq.ndrec (motive := Foundation.Logic.Derivation (presentation P) Γ)
    (.hypothesis ⟨i, bound⟩) claim

/-- Apply a chain of unary reductions to a proof of its premise. -/
def unary {X Y} {F : P.Family X} (r : Route L X Y)
    (child : Proof Γ Y (P.unary r F)) : Proof Γ X F :=
  Foundation.Logic.Derivation.cutRule (T := presentation P) (Γ := Γ)
    (Rule.transport r F) (fun _ => child)

/-- Apply one primitive unary rule. -/
def step {X Y} {F : P.Family X} (e : L.Unary X Y)
    (child : Proof Γ Y (P.unary (.primitive e) F)) : Proof Γ X F :=
  unary (.primitive e) child

/-- Apply a two-premise rule, retaining both uses even for a shared premise. -/
def binary {X Y Z} {F : P.Family X} (e : L.Binary X Y Z)
    (left : Proof Γ Y (P.left e F))
    (right : Proof Γ Z (P.right e F)) : Proof Γ X F :=
  Foundation.Logic.Derivation.cutRule (T := presentation P) (Γ := Γ)
    (Rule.binary e F) (Fin.cases left (fun _ => right))

/-- Contract repeated assumptions without deleting their occurrences. -/
def contract {A : Claim P} {n X F} (d : Proof (Context.copies n A) X F) :
    Proof (Context.one A) X F :=
  d.substitute (fun _ => .hypothesis 0)

open CategoryTheory in
theorem contract_arrow {A : Claim P} {n X F} (d : Proof (Context.copies n A) X F) :
    d.contract.arrow = Context.diagonal A n ≫ d.arrow := by
  rw [← Foundation.Logic.Derivation.arrow_substitute, Context.diagonal,
    Foundation.Logic.Polygraph.Cell.forest_ofForest]
  rfl

/-- The machine index attached to each hypothesis position. -/
def machines (Γ : Context P) : Fin Γ.length → K.Machine :=
  fun i => L.machine (Γ.claim i).object

/-- Pure code generation uses only the rule names, parameter indices, and
registered compiler syntax. It does not need an interpretation of parameters. -/
def plan {A : Claim P} : Foundation.Logic.Derivation (presentation P) Γ A →
    Plan K (machines (P := P) Γ) (L.machine A.object)
  | .hypothesis i => .hypothesis i _ rfl
  | .apply (Rule.transport r _) children => .unary r.compiler (plan (children 0))
  | .apply (Rule.binary e _) children =>
      .binary (L.binaryCompilers e).1 (L.binaryCompilers e).2
        (plan (children 0)) (plan (children 1))

/--
Run the proof's plan and return the emitted code paired with its hypothesis index, in branch
order.
-/
def run {X F} (d : Proof Γ X F) (code : K.Code (L.machine X)) :
    List (Nat × Sigma K.Code) :=
  (plan d).run code |>.map (fun (i, packed) => (i.val, packed))

theorem plan_substitute {A : Claim P}
    (d : Foundation.Logic.Derivation (presentation P) Γ A)
    (replacement : ∀ i, Foundation.Logic.Derivation (presentation P) Δ (Γ.claim i)) :
    plan (d.substitute replacement) =
      (plan d).substitute (fun i => plan (replacement i)) := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun A d => plan (d.substitute replacement) =
      (plan d).substitute (fun i => plan (replacement i)))
    (fun _ => rfl) (fun rule children ih => ?_) d
  cases rule with
  | transport r F => exact congrArg (Plan.unary r.compiler) (ih 0)
  | binary e F =>
      exact congrArg₂
        (Plan.binary (L.binaryCompilers e).1 (L.binaryCompilers e).2) (ih 0) (ih 1)

/-- Each original output survives contraction, in the same order, at position zero. -/
theorem run_contract {A : Claim P} {n X F} (d : Proof (Context.copies n A) X F)
    (code : K.Code (L.machine X)) :
    d.contract.run code = (d.run code).map (fun x => (0, x.2)) := by
  rw [run, contract, plan_substitute, run]
  have h := Plan.run_reindex (N := machines (Context.one A))
    (fun _ : Fin n => (0 : Fin 1)) (plan d) code
  rw [show ((plan d).substitute (targets := machines (Context.one A))
      (fun _ => plan (P := P) (Γ := Context.one A) (.hypothesis 0))).run code = _ from h]
  simp only [List.map_map, Function.comp_def, Fin.val_zero]
  rfl

theorem run_length {X F} (d : Crypto.Proof Γ X F) (code : K.Code (L.machine X)) :
    (run d code).length = (plan d).paths.length := by
  rw [run, List.length_map, Plan.run_length]

theorem run_ne_nil {X F} (d : Crypto.Proof Γ X F) (code : K.Code (L.machine X)) :
    run d code ≠ [] := by
  rw [run, Ne, List.map_eq_nil_iff]
  exact (plan d).run_ne_nil code

end Proof

/-- A genuinely symbolic choice of parameter language. Pullback expressions
are constructors; interpretation is supplied in a different module. -/
inductive FamilyExpr {K : CodeSystem} {L : Language.{a, b} K}
    (Seed : L.Object → Type p) : L.Object → Type (max a b p) where
  /-- Introduce a seed parameter for the chosen object. -/
  | atom {X} : Seed X → FamilyExpr Seed X
  /-- Record transport of a parameter expression along a route. -/
  | unary {X Y} : Route L X Y → FamilyExpr Seed X → FamilyExpr Seed Y
  /-- Form the expression for the first premise of a binary rule. -/
  | left {X Y Z} : L.Binary X Y Z → FamilyExpr Seed X → FamilyExpr Seed Y
  /-- Form the expression for the second premise of a binary rule. -/
  | right {X Y Z} : L.Binary X Y Z → FamilyExpr Seed X → FamilyExpr Seed Z

/-- Build public parameters freely from seeds and formal applications of rule pullbacks. -/
def Params.symbolic {K : CodeSystem} {L : Language.{a, b} K}
    (Seed : L.Object → Type p) : Params L where
  Family := FamilyExpr Seed
  unary := FamilyExpr.unary
  left := FamilyExpr.left
  right := FamilyExpr.right

end Crypto
