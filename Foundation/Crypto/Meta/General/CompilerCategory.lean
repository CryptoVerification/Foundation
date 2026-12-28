import Foundation.Crypto.Meta.General.Normalization

/-! The free category of typed compiler chains, and its lifts to machines
equipped with execution certificates. A branch transforms witnesses. A
security reduction additionally needs a quantitative loss inequality. -/

open Crypto (CodeSystem Compiler CompilerChain Language Route Signature)

namespace CryptoLogic.General

open CategoryTheory

universe u v a b
set_option backward.isDefEq.respectTransparency false

structure MachineIndex (K : CodeSystem) where
  machine : K.Machine

namespace MachineIndex

instance category (K : CodeSystem) : Category (MachineIndex K) where
  Hom m n := CompilerChain K m.machine n.machine
  id m := .nil m.machine
  comp := CompilerChain.append
  id_comp _ := rfl
  comp_id := CompilerChain.append_nil
  assoc := CompilerChain.append_assoc

def codes (K : CodeSystem) : MachineIndex K ⥤ Type where
  obj m := K.Code m.machine
  map f := ↾f.run
  map_id _ := rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ (CompilerChain.run_append f g)

end MachineIndex

-- The bundled specification keeps goals and execution resources at independent levels.
set_option linter.checkUnivs false in
/-- The machine is part of the object. Arrows can cross backends. -/
structure ExecutionObject (K : CodeSystem) where
  machine : K.Machine
  spec : SecurityObject.{u, v} K machine

namespace ExecutionObject

variable {K : CodeSystem} {X Y Z : ExecutionObject.{u, v} K}

structure Hom (X Y : ExecutionObject.{u, v} K) where
  transform : CryptoLogic.AdversaryTransform X.spec.goal Y.spec.goal
  chain : CompilerChain K X.machine Y.machine
  mapWitness : ∀ F A, X.spec.Witness F A →
    Y.spec.Witness (transform.mapFamily F) (transform.mapAdversaryFamily F A)
  code_eq : ∀ F A W, (mapWitness F A W).code = chain.run W.code

namespace Hom

def ofTransform (f : CertifiedTransform X.spec Y.spec) : Hom X Y where
  transform := f.transform
  chain := f.compiler.chain
  mapWitness := f.mapWitness
  code_eq F A W := (f.code_eq F A W).trans (f.compiler.chain_run W.code).symm

def asTransform (f : Hom X Y) : CertifiedTransform X.spec Y.spec where
  transform := f.transform
  compiler := f.chain.toCompiler
  mapWitness := f.mapWitness
  code_eq F A W := (f.code_eq F A W).trans (f.chain.run_toCompiler W.code).symm

theorem ext {f g : Hom X Y} (t : f.transform = g.transform) (c : f.chain = g.chain)
    (w : HEq f.mapWitness g.mapWitness) : f = g := by
  cases f; cases g
  cases t; cases c; cases w
  rfl

theorem roundTrip (f : Hom X Y) : ofTransform f.asTransform = f :=
  ext rfl (Compiler.chain_toCompiler _) HEq.rfl

def identity (X : ExecutionObject.{u, v} K) : Hom X X :=
  ofTransform (.id X.spec)

def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  transform := (f.asTransform.comp g.asTransform).transform
  chain := f.chain.append g.chain
  mapWitness F A W := g.mapWitness _ _ (f.mapWitness F A W)
  code_eq F A W := by rw [g.code_eq, f.code_eq, CompilerChain.run_append]

end Hom

instance category (K : CodeSystem) : Category (ExecutionObject.{u, v} K) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.comp
  id_comp _ := rfl
  comp_id f := Hom.ext rfl f.chain.append_nil HEq.rfl
  assoc f g h := Hom.ext rfl (f.chain.append_assoc g.chain h.chain) HEq.rfl

theorem ofTransform_comp (f : CertifiedTransform X.spec Y.spec)
    (g : CertifiedTransform Y.spec Z.spec) :
    (Hom.ofTransform (X := X) (Y := Z) (f.comp g) : X ⟶ Z) =
      (show X ⟶ Y from Hom.ofTransform (X := X) (Y := Y) f) ≫
        (show Y ⟶ Z from Hom.ofTransform (X := Y) (Y := Z) g) := rfl

def machines (K : CodeSystem) : ExecutionObject.{u, v} K ⥤ MachineIndex K where
  obj X := ⟨X.machine⟩
  map := Hom.chain
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Execution retains the chosen resource and both correctness proofs. -/
def witnesses (K : CodeSystem) : ExecutionObject.{u, v} K ⥤ Type (max u v) where
  obj X := Σ F, Σ A, X.spec.Witness F A
  map f := ↾fun x => ⟨_, _, f.mapWitness x.1 x.2.1 x.2.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The code in the certificate is exactly that produced by compiling. -/
def emitted (K : CodeSystem) :
    witnesses.{u, v} K ⟶ machines K ⋙ MachineIndex.codes K ⋙ uliftFunctor.{max u v, 0} where
  app _ := ↾fun x => ULift.up x.2.2.code
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (f.code_eq x.1 x.2.1 x.2.2)

end ExecutionObject
end CryptoLogic.General

namespace CryptoLogic.General

open CategoryTheory

universe u v a b
set_option backward.isDefEq.respectTransparency false

-- The underlying execution object retains both universe levels.
set_option linter.checkUnivs false in
/-- The stricter category uses the same objects. Its arrows certify that
the transformation alone transports a bound on security. -/
structure CertifiedObject (K : CodeSystem) where
  exec : ExecutionObject.{u, v} K

namespace CertifiedObject

variable {K : CodeSystem} {X Y Z : CertifiedObject.{u, v} K}

abbrev of {m : K.Machine} (X : SecurityObject.{u, v} K m) : CertifiedObject K := ⟨⟨m, X⟩⟩

structure Hom (X Y : CertifiedObject.{u, v} K) where
  implementation : X.exec ⟶ Y.exec
  loss : AdvantageBound
  negligible : loss.PreservesNegligible
  bound : ∀ {n} (I : X.exec.spec.goal.Instance n) (A : X.exec.spec.goal.Adversary n I),
    X.exec.spec.goal.advantage n I A ≤ loss.eval n
      (Y.exec.spec.goal.advantage n (implementation.transform.mapInstance I)
        (implementation.transform.reduce I A))

namespace Hom

def ofReduction (f : CertifiedReduction X.exec.spec Y.exec.spec) : Hom X Y where
  implementation := ExecutionObject.Hom.ofTransform f.toTransform
  loss := f.reduction.loss
  negligible := f.negligible
  bound := f.reduction.advantage_le

def asReduction (f : Hom X Y) : CertifiedReduction X.exec.spec Y.exec.spec where
  reduction := ⟨f.implementation.transform.mapInstance, f.implementation.transform.reduce,
    f.loss, f.bound⟩
  compiler := f.implementation.chain.toCompiler
  mapWitness := f.implementation.mapWitness
  code_eq := f.implementation.asTransform.code_eq
  negligible := f.negligible

theorem ext {f g : Hom X Y} (i : f.implementation = g.implementation) (l : f.loss = g.loss) :
    f = g := by
  cases f; cases g
  cases i; cases l
  rfl

theorem roundTrip (f : Hom X Y) : ofReduction f.asReduction = f :=
  ext f.implementation.roundTrip rfl

def identity (X : CertifiedObject.{u, v} K) : Hom X X := ofReduction (.id X.exec.spec)

def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  implementation := f.implementation ≫ g.implementation
  loss := f.loss.comp g.loss
  negligible := AdvantageBound.comp_preservesNegligible _ _ f.negligible g.negligible
  bound := (f.asReduction.comp g.asReduction).reduction.advantage_le

end Hom

instance category (K : CodeSystem) : Category (CertifiedObject.{u, v} K) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.comp
  id_comp f := Hom.ext (Category.id_comp f.implementation) rfl
  comp_id f := Hom.ext (Category.comp_id f.implementation) rfl
  assoc f g h := Hom.ext (Category.assoc f.implementation g.implementation h.implementation) rfl

def executions (K : CodeSystem) : CertifiedObject.{u, v} K ⥤ ExecutionObject.{u, v} K where
  obj := exec
  map := Hom.implementation
  map_id _ := rfl
  map_comp _ _ := rfl

def problems (K : CodeSystem) : CertifiedObject.{u, v} K ⥤ Problem.{u} where
  obj X := X.exec.spec.problem
  map f := f.asReduction.asHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The family and the adversary associated to an execution witness are
exactly the ones transformed by the quantitative reduction. -/
def represented (K : CodeSystem) :
    executions.{u, v} K ⋙ ExecutionObject.witnesses K ⟶
      problems K ⋙ Problem.goals ⋙ CryptoGoal.experiments ⋙ uliftFunctor.{v, u} where
  app _ := ↾fun x => ULift.up ⟨x.1, x.2.1⟩
  naturality _ _ _ := rfl

end CertifiedObject

namespace CertifiedReduction
open CertifiedObject

variable {K : CodeSystem} {m n k : K.Machine} {X : SecurityObject.{u, v} K m}
  {Y : SecurityObject.{u, v} K n} {Z : SecurityObject.{u, v} K k}

/-- Forget identity and associativity nodes in the compiler syntax only. -/
def arrow (f : CertifiedReduction X Y) : of X ⟶ of Y := Hom.ofReduction f

theorem arrow_id (X : SecurityObject.{u, v} K m) : (id X).arrow = 𝟙 (of X) := rfl

theorem arrow_comp (f : CertifiedReduction X Y) (g : CertifiedReduction Y Z) :
    (f.comp g).arrow = f.arrow ≫ g.arrow := rfl

theorem arrow_run (f : CertifiedReduction X Y) (code : K.Code m) :
    f.arrow.implementation.chain.run code = f.compiler.run code := f.compiler.chain_run code

theorem arrow_witness (f : CertifiedReduction X Y) (F A W) :
    f.arrow.implementation.mapWitness F A W = f.mapWitness F A W := rfl

theorem arrow_problem (f : CertifiedReduction X Y) :
    (problems K).map f.arrow = f.asHom := rfl

end CertifiedReduction

end CryptoLogic.General

namespace Crypto.Route

open CryptoLogic.General CategoryTheory
universe u v a b

variable {K : CodeSystem} {L : Language.{a, b} K} (S : Signature.{u, v} L)
  {X Y Z : L.Object}

def interpret (r : Route L X Y) :
    CertifiedObject.of (S.interpret X) ⟶ CertifiedObject.of (S.interpret Y) :=
  (r.eval S).arrow

theorem interpret_seq (f : Route L X Y) (g : Route L Y Z) :
    (f.seq g).interpret S = f.interpret S ≫ g.interpret S := rfl

theorem interpret_compiler (r : Route L X Y) :
    (r.interpret S).implementation.chain = r.compiler.chain :=
  congrArg Compiler.chain (r.eval_compiler S)

end Crypto.Route
