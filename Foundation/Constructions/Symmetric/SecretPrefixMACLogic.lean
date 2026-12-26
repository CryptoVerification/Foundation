import Foundation.Constructions.Symmetric.SecretPrefixMACGoal
import Foundation.Crypto.Semantics.Oracle.ServiceCompiler
import Foundation.Crypto.Logic.General.Backends
import Foundation.Crypto.Logic.Presented.Compilation
import Foundation.Crypto.Logic.Presented.Resources

/-! One pure inference from the ROM premise to the constructed MAC.
The compiler is the fixed simulator link. Settings, execution witnesses,
security hypotheses and asymptotic estimates enter only the interpretation. -/
namespace Foundation.Symmetric.SecretPrefixMAC.Whole.Logic

open CryptoLogic.General CryptoLogic.General.Backends
open CryptoOracle.Interactive
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

inductive Object where
  | constructed | rom
  deriving DecidableEq, Repr

inductive Rule : Object → Object → Type where
  | simulate : Rule .constructed .rom

abbrev language : Language system where
  Object := Object
  machine _ := Kind.interactive
  Unary := Rule
  unaryCompiler := fun rule => match rule with
    | .simulate => .primitive (Primitive.interactive (ServiceCompiler.compiler .simulate))
  Binary := fun _ _ _ => PEmpty
  binaryCompilers := fun e => nomatch e

abbrev parameters : CryptoLogic.Presented.Parameters language where
  Family _ := Unit
  unary _ _ := ()
  left e := nomatch e
  right e := nomatch e

abbrev context : CryptoLogic.Presented.Context parameters where
  length := 1
  claim _ := ⟨Object.rom, ()⟩

def proof : CryptoLogic.Presented.Derivation parameters context Object.constructed () :=
  CryptoLogic.Presented.Derivation.transport (P := parameters) (Γ := context)
    (.primitive Rule.simulate) ()
    (Foundation.Logic.Derivation.hypothesis
      (T := CryptoLogic.Presented.presentation parameters) (Γ := context) 0)

/-- Pure extraction emits exactly one program, addressed to the ROM premise. -/
theorem run (code : CryptoOracle.Interactive.Code) :
    CryptoLogic.Presented.Derivation.run proof code =
      [(0, ⟨Kind.interactive, ServiceCompiler.link .simulate code⟩)] := rfl

/-- The action of the context morphism in the List Kleisli category
retains the typed position and the same linked code. -/
theorem programs_run (code : CryptoOracle.Interactive.Code) :
    (CryptoLogic.Presented.programs parameters).map proof.arrow.op ⟨(0 : Fin 1), code⟩ =
      [⟨(0 : Fin 1), ServiceCompiler.link .simulate code⟩] := rfl

#guard match CryptoLogic.Presented.Derivation.run proof
    ([.native .halt] : CryptoOracle.Interactive.Code) with
  | [(0, ⟨Kind.interactive, image⟩)] =>
      ServiceCompiler.load image == some (.simulate, [.native .halt])
  | _ => false

variable {s : Settings} {X : CryptoOracle.WholeRuntime (Whole.source s)}
  {Y : CryptoOracle.WholeRuntime (Whole.target s)}
  (T : CryptoOracle.WholeRuntime.WholeReduction (Whole.reduction s) X Y)
  (he : T.compiler = ServiceCompiler.compiler .simulate)
  (hLoss : (Whole.loss s).PreservesNegligible)

noncomputable def signature : Signature language where
  interpret := fun o => match o with
    | .constructed => runtimeObject X
    | .rom => runtimeObject Y
  unary := fun e => match e with
    | .simulate => Interactive.reduction T hLoss
  unary_compiler := by
    intro a b e
    cases e
    change Compiler.primitive (K := system) (Primitive.interactive T.compiler) = _
    rw [he]
  binary := fun e => nomatch e
  left_compiler := fun e => nomatch e
  right_compiler := fun e => nomatch e

noncomputable def interpretation :
    CryptoLogic.Presented.Interpretation parameters (signature T he hLoss) where
  family := fun {o} _ => match o with
    | .constructed => Whole.family
    | .rom => Whole.family
  unary := by
    intro a b r _
    induction r with
    | identity _ => rfl
    | primitive e => cases e; rfl
    | seq first second hf hs =>
      change _ = (second.eval (signature T he hLoss)).reduction.mapFamily
        ((first.eval (signature T he hLoss)).reduction.mapFamily _)
      rw [← hf, ← hs]
  left := fun e => nomatch e
  right := fun e => nomatch e

include T he in
/-- The execution statement does not require an asymptotic hypothesis.
The target family is the merge of the original program at every index. -/
theorem execution (A : AdversaryFamily (Whole.source s) Whole.family)
    (W : X.Witness Whole.family A) :
    Y.ExecutesWithin Whole.family (ServiceCompiler.link .simulate W.code) ∧
    Y.Realizes Whole.family (fun i => Whole.merge s i (A i))
      (ServiceCompiler.link .simulate W.code) := by
  have ht := T.compiler_executes Whole.family A W
  have hr := T.realizes_emitted Whole.family A W
  rw [he] at ht hr
  exact ⟨ht, hr⟩

/-- The interpreted proof returns the entire original target witness,
including the precise adversary family and both runtime guarantees. -/
theorem runWitnesses (A : AdversaryFamily (Whole.source s) Whole.family)
    (W : X.Witness Whole.family A) :
    (interpretation T he hLoss).runWitnesses proof A (Interactive.runtimeWitness W) =
      [⟨(0 : Fin 1), fun i => Whole.merge s i (A i),
        Interactive.runtimeWitness (T.mapWitness Whole.family A W)⟩] := rfl

theorem emitted (A : AdversaryFamily (Whole.source s) Whole.family)
    (W : X.Witness Whole.family A) :
    ((interpretation T he hLoss).runWitnesses proof A
      (Interactive.runtimeWitness W)).map CertifiedOutput.emitted =
      [(0, ⟨Kind.interactive, ServiceCompiler.link .simulate W.code⟩)] :=
  ((interpretation T he hLoss).runWitnesses_emitted proof A
    (Interactive.runtimeWitness W)).trans (run W.code)

theorem loss (ε : Fin 1 → Nat → ℝ≥0∞) (i : Nat) :
    ((interpretation T he hLoss).loss proof).eval ε i = ε 0 i + Whole.error s i := rfl

include T he hLoss in
theorem bounded (ε : Nat → ℝ≥0∞)
    (h : BoundedByOnWithin (Whole.target s) Y.adversaries Whole.family ε) :
    BoundedByOnWithin (Whole.source s) X.adversaries Whole.family
      (fun i => ε i + Whole.error s i) :=
  (interpretation T he hLoss).bounded proof (fun _ => ε) (fun _ => h)

include T he hLoss in
theorem secure (h : SecureOnWithin (Whole.target s) Y.adversaries Whole.family) :
    SecureOnWithin (Whole.source s) X.adversaries Whole.family :=
  (interpretation T he hLoss).sound proof (fun _ => h)

/-- The ROM premise is available uniformly for every represented
budgeted family, including any subclass with extra execution obligations. -/
theorem rom_premise (Y : CryptoOracle.WholeRuntime (Whole.target s)) :
    BoundedByOnWithin (Whole.target s) Y.adversaries Whole.family (Whole.romBound s) :=
  fun A _ i => Whole.rom_bounded s A trivial i

include T he hLoss in
theorem concrete :
    BoundedByOnWithin (Whole.source s) X.adversaries Whole.family
      (fun i => Whole.romBound s i + Whole.error s i) :=
  bounded T he hLoss _ (rom_premise Y)

include T he in
theorem secure_of_growth (growth : Growth s)
    (hk : ∀ᶠ i in Filter.atTop, i ≤ s.κ i) :
    SecureOnWithin (Whole.source s) X.adversaries Whole.family :=
  secure T he (Whole.loss_of_growth s growth)
    (SecureOnWithin.of_boundedBy (rom_premise Y) (Whole.rom_negligible s growth hk))

end Foundation.Symmetric.SecretPrefixMAC.Whole.Logic
