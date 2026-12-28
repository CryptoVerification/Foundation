module

public import Foundation.Crypto.Logic.General.Tree
public import Foundation.Crypto.Proof

/-!
# Security models for proof syntax

Security is an interpretation of the pure presentation. The public-family interpretation must
commute with every parameter pullback. Code generation does not receive this interpretation.
-/

@[expose] public section

namespace Crypto
open CryptoLogic

open General
universe u v a b p

/--
An interpretation of public parameters as instance families compatible with the signature's rule
transformations.
-/
structure Model {K : CodeSystem} {L : Language.{a, b} K}
    (P : Params.{a, b, p} L) (S : Signature.{u, v} L) where
  /-- Interpret public parameters as a concrete family of instances. -/
  family : ∀ {X}, P.Family X → InstanceFamily (S.interpret X).goal
  /-- Public parameter transport agrees with the reduction along every unary route. -/
  unary : ∀ {X Y} (r : Route L X Y) F,
    family (P.unary r F) = (r.eval S).reduction.mapFamily (family F)
  /-- The left parameter map agrees with the first adversary transformation on instances. -/
  left : ∀ {X Y Z} (e : L.Binary X Y Z) F,
    family (P.left e F) = (S.binary e).left.transform.mapFamily (family F)
  /-- The right parameter map agrees with the second transformation on instances. -/
  right : ∀ {X Y Z} (e : L.Binary X Y Z) F,
    family (P.right e F) = (S.binary e).right.transform.mapFamily (family F)

namespace Model

variable {K : CodeSystem} {L : Language.{a, b} K}
  {P : Params.{a, b, p} L} {S : Signature.{u, v} L}

/-- Interpret a parameter-free language. Only primitive rules need proofs.
Identity and composition follow by induction on the route. -/
def unit (S : Signature.{u, v} L)
    (family : ∀ X, InstanceFamily (S.interpret X).goal)
    (unary : ∀ {X Y} (e : L.Unary X Y),
      family Y = (S.unary e).reduction.mapFamily (family X))
    (left : ∀ {X Y Z} (e : L.Binary X Y Z),
      family Y = (S.binary e).left.transform.mapFamily (family X))
    (right : ∀ {X Y Z} (e : L.Binary X Y Z),
      family Z = (S.binary e).right.transform.mapFamily (family X)) :
    Model (.unit L) S where
  family := fun {X} _ => family X
  unary := by
    intro X Y r _
    induction r with
    | identity => rfl
    | primitive e => exact unary e
    | seq r s hr hs =>
      change _ = (s.eval S).reduction.mapFamily ((r.eval S).reduction.mapFamily _)
      rw [← hr (), ← hs ()]
  left := fun e _ => left e
  right := fun e _ => right e

/-- Interpret each hypothesis while retaining its position in the context. -/
def context (M : Model P S) (Γ : Crypto.Context P) : General.Context S where
  length := Γ.length
  claim i := ⟨(Γ.claim i).object, M.family (Γ.claim i).family⟩

/-- The proof-relevant security model keeps the actual registered trees,
including their selected loss and execution certificates. -/
def treeModel (M : Model P S) (Γ : Crypto.Context P) :
    Foundation.Logic.Model (presentation P) where
  Carrier := fun A => General.Tree S (M.context Γ) A.object (M.family A.family)
  operation := fun rule children => match rule with
    | .transport r F => General.Tree.transport r (M.family F) (M.unary r F ▸ children 0)
    | .binary e F => General.Tree.binary e (M.family F)
        (M.left e F ▸ children 0) (M.right e F ▸ children 1)

/-- Interpret a syntactic proof as a tree carrying instance families at every node. -/
def tree (M : Model P S) {Γ : Crypto.Context P} {A : Claim P}
    (d : Foundation.Logic.Derivation (presentation P) Γ A) :
    General.Tree S (M.context Γ) A.object (M.family A.family) :=
  d.denote (M.treeModel Γ) (fun i => General.Tree.hypothesis (S := S) (Γ := M.context Γ) i)

/-- Family equality transports commute with replacing hypothesis trees. -/
private theorem substitute_cast {Γ Δ : General.Context S} {X}
    {F G : InstanceFamily (S.interpret X).goal} (h : F = G)
    (t : General.Tree S Γ X F)
    (replacement : ∀ i, General.Tree S Δ (Γ.claim i).object (Γ.claim i).family) :
    (h ▸ t : General.Tree S Γ X G).substitute replacement =
      h ▸ t.substitute replacement := by cases h; rfl

/-- Interpreting cut keeps the entire proof tree, including loss and witnesses. -/
theorem tree_substitute (M : Model P S) {Γ Δ : Crypto.Context P}
    {A : Claim P} (d : Foundation.Logic.Derivation (presentation P) Γ A)
    (replacement : ∀ i, Foundation.Logic.Derivation (presentation P) Δ (Γ.claim i)) :
    M.tree (d.substitute replacement) =
      (M.tree d).substitute (fun i => M.tree (replacement i)) := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun A d => M.tree (d.substitute replacement) =
      (M.tree d).substitute (fun i => M.tree (replacement i)))
    (fun _ => rfl) (fun rule children ih => ?_) d
  cases rule with
  | transport r F =>
      change General.Tree.transport r (M.family F)
        (M.unary r F ▸ M.tree ((children 0).substitute replacement)) =
        General.Tree.transport r (M.family F)
          ((M.unary r F ▸ M.tree (children 0)).substitute _)
      erw [substitute_cast, ih 0]
  | binary e F =>
      change General.Tree.binary e (M.family F)
        (M.left e F ▸ M.tree ((children 0).substitute replacement))
        (M.right e F ▸ M.tree ((children 1).substitute replacement)) =
        General.Tree.binary e (M.family F)
          ((M.left e F ▸ M.tree (children 0)).substitute _)
          ((M.right e F ▸ M.tree (children 1)).substitute _)
      erw [substitute_cast, substitute_cast, ih 0, ih 1]
      rfl

/-- Truth-valued semantics is a separate model of the same presentation. -/
def securityModel (M : Model P S) : Foundation.Logic.Model (presentation P) where
  Carrier := fun A => (S.interpret A.object).Secure (M.family A.family)
  operation := fun rule children => match rule with
    | .transport r F => (r.eval S).secure (M.family F) (M.unary r F ▸ children 0)
    | .binary e F => (S.binary e).secure (M.family F)
        (M.left e F ▸ children 0) (M.right e F ▸ children 1)

theorem sound (M : Model P S) {Γ : Crypto.Context P} {A : Claim P}
    (d : Foundation.Logic.Derivation (presentation P) Γ A)
    (hypotheses : ∀ i, (S.interpret (Γ.claim i).object).Secure (M.family (Γ.claim i).family)) :
    (S.interpret A.object).Secure (M.family A.family) :=
  (M.securityModel.semantics.map d.arrow (PLift.up hypotheses)).down 0

/-- Supply the two premises independently, in context order. -/
theorem sound₂ (M : Model P S) {claims : Fin 2 → Claim P} {X F}
    (proof : Proof (P := P) ⟨2, claims⟩ X F)
    (first : (S.interpret (claims 0).object).Secure (M.family (claims 0).family))
    (second : (S.interpret (claims 1).object).Secure (M.family (claims 1).family)) :
    (S.interpret X).Secure (M.family F) :=
  M.sound proof (Fin.forall_fin_two.mpr ⟨first, second⟩)

/-- Reindexing a semantic family changes no compiler plan. -/
private theorem plan_cast {Γ : General.Context S} {X} {F G : InstanceFamily (S.interpret X).goal}
    (h : F = G) (tree : General.Tree S Γ X F) :
    (h ▸ tree : General.Tree S Γ X G).plan = tree.plan := by cases h; rfl

theorem tree_plan (M : Model P S) {Γ : Crypto.Context P} {A : Claim P}
    (d : Foundation.Logic.Derivation (presentation P) Γ A) :
    (M.tree d).plan = Crypto.Proof.plan d := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun A d => (M.tree d).plan = Crypto.Proof.plan d)
    (fun _ => rfl) (fun rule children ih => ?_) d
  cases rule with
  | transport r F =>
      change Plan.unary r.compiler (M.unary r F ▸ M.tree (children 0)).plan = _
      rw [plan_cast, ih 0]
      rfl
  | binary e F =>
      change Plan.binary (L.binaryCompilers e).1 (L.binaryCompilers e).2
        (M.left e F ▸ M.tree (children 0)).plan (M.right e F ▸ M.tree (children 1)).plan = _
      erw [plan_cast, plan_cast, ih 0, ih 1]
      rfl

end Model

namespace FamilyExpr

variable {K : CodeSystem} {L : Language.{a, b} K} {Seed : L.Object → Type p}

/-- Evaluate a symbolic parameter by interpreting seeds and following the rule transformations. -/
def eval (S : Signature.{u, v} L)
    (atoms : ∀ X, Seed X → InstanceFamily (S.interpret X).goal) :
    {X : L.Object} → FamilyExpr Seed X → InstanceFamily (S.interpret X).goal
  | X, .atom seed => atoms X seed
  | _, .unary r F => (r.eval S).reduction.mapFamily (eval S atoms F)
  | _, .left e F => (S.binary e).left.transform.mapFamily (eval S atoms F)
  | _, .right e F => (S.binary e).right.transform.mapFamily (eval S atoms F)

end FamilyExpr

/-- Interpret a symbolic parameter by specifying only its atoms. -/
def Model.symbolic {K : CodeSystem} {L : Language.{a, b} K} {Seed : L.Object → Type p}
    (S : Signature.{u, v} L)
    (atoms : ∀ X, Seed X → InstanceFamily (S.interpret X).goal) :
    Model (Params.symbolic Seed) S where
  family := FamilyExpr.eval S atoms
  unary := by intros; rfl
  left := by intros; rfl
  right := by intros; rfl

end Crypto
