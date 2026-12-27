import Foundation.Crypto.Logic.General.Backends
import Foundation.Crypto.Logic.Presented.Compilation
import Foundation.Crypto.Logic.Presented.Resources
import Foundation.Examples.PRGEncryption
import Foundation.Examples.WholeOracleAttack

namespace CryptoLogic.General.Examples

open Backends Foundation.Symmetric

set_option backward.isDefEq.respectTransparency false

-- A masking target cannot be supplied to an interactive source compiler.
#guard_msgs (drop info) in
#check_failure Compiler.comp (K := system)
  (Compiler.primitive (Primitive.mask true))
  (Compiler.primitive (Primitive.interactive .identity))

-- The cross-machine compiler has a computable syntax encoding.
/-- info: true -/
#guard_msgs in
#eval match Encodable.decode (α := Primitive Kind.native Kind.masking)
    (Encodable.encode (Primitive.mask true)) with
  | some (.mask side) => side
  | none => false

inductive Object where
  | plain | masked | oracleSource | oracleTarget
  deriving DecidableEq, Repr

def machine : Object → Kind
  | .plain => .native
  | .masked => .masking
  | .oracleSource | .oracleTarget => .interactive

inductive Unary : Object → Object → Type where
  | relax : Unary .oracleSource .oracleTarget

/-- Retaining the source assumption lets us test two different target
machines with one binary rule. -/
inductive Binary : Object → Object → Object → Type where
  | retainAndMask : Binary .plain .plain .masked

abbrev language : Language system where
  Object := Object
  machine := machine
  Unary := Unary
  unaryCompiler := fun e => match e with | .relax => .primitive (.interactive .identity)
  Binary := Binary
  binaryCompilers := fun e => match e with
    | .retainAndMask => (Compiler.identity (K := system) Kind.native, .primitive (.mask true))

/-- This presentation has one public family per object. Its interpretation
will supply the message pair or the oracle instance at each parameter. -/
abbrev parameters : Presented.Parameters language where
  Family := fun _ => Unit
  unary := fun _ _ => ()
  left := fun _ _ => ()
  right := fun _ _ => ()

abbrev mixedContext : Presented.Context parameters where
  length := 2
  claim := Fin.cases ⟨.plain, ()⟩ (fun _ => ⟨.masked, ()⟩)

def mixed : Presented.Derivation parameters mixedContext .plain () :=
  Presented.Derivation.binary (P := parameters) (Γ := mixedContext) Binary.retainAndMask ()
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := mixedContext) 0)
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := mixedContext) 1)

abbrev oracleContext : Presented.Context parameters where
  length := 1
  claim _ := ⟨.oracleTarget, ()⟩

def oracle : Presented.Derivation parameters oracleContext .oracleSource () :=
  Presented.Derivation.transport (P := parameters) (Γ := oracleContext) (.primitive Unary.relax) ()
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := oracleContext) 0)

/-- Only finite backend tags and finite code are inspected here. -/
def summary : Sigma system.Code → Kind × Bool × Nat
  | ⟨.native, code⟩ => (.native, false, code.length)
  | ⟨.masking, .native code⟩ => (.masking, false, code.length)
  | ⟨.masking, .masked side code⟩ => (.masking, side, code.length)
  | ⟨.interactive, code⟩ => (.interactive, false, code.length)

/-- The two positions retain different machine types in the program functor. -/
theorem mixed_programs (code : Machine.Program) :
    (Presented.programs parameters).map mixed.arrow.op ⟨(0 : Fin 1), code⟩ =
      [⟨(0 : Fin 2), code⟩, ⟨(1 : Fin 2), Machine.Masking.Code.masked true code⟩] := rfl

theorem mixed_run (code : Machine.Program) :
    Presented.Derivation.run mixed code =
      [(0, ⟨Kind.native, code⟩), (1, ⟨Kind.masking, .masked true code⟩)] := rfl

/-- info: true -/
#guard_msgs in
#eval (Presented.Derivation.run mixed [.randomBit .output, .halt]).map (fun (i, code) => (i, summary code)) ==
  [(0, Kind.native, false, 2), (1, Kind.masking, true, 2)]

/-- Substitute a one-step identity proof at each open position. -/
def replacement : Foundation.Logic.Polygraph.Forest mixedContext mixedContext :=
  fun i => Presented.Derivation.transport (P := parameters) (Γ := mixedContext)
    (.identity (mixedContext.claim i).object) (mixedContext.claim i).family
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := mixedContext) i)

def substituted : Presented.Derivation parameters mixedContext .plain () :=
  mixed.substitute replacement

theorem substituted_run (code : Machine.Program) :
    Presented.Derivation.run substituted code = Presented.Derivation.run mixed code := rfl

/-- info: true -/
#guard_msgs in
#eval
  (Presented.Derivation.run substituted [.randomBit .output, .halt]).map (fun (i, c) => (i, summary c)) ==
    (Presented.Derivation.run mixed [.randomBit .output, .halt]).map (fun (i, c) => (i, summary c))

theorem oracle_run (code : CryptoOracle.Interactive.Code) :
    Presented.Derivation.run oracle code = [(0, ⟨Kind.interactive, code⟩)] := rfl

/-- info: true -/
#guard_msgs in
#eval (Presented.Derivation.run oracle CryptoOracle.Examples.adaptiveCode).map
  (fun (i, code) => (i, summary code)) == [(0, Kind.interactive, false, 4)]

abbrev G := Foundation.Symmetric.Examples.testGenerator

def time : Nat → Nat := fun _ => 2

-- Both emitted machines run the same random instruction. Only the masking
-- branch pays for preparing the challenge.
/-- info: [[(0, some false, 2), (1, some false, 31)], [(0, some true, 2), (1, some true, 31)]] -/
#guard_msgs in
#eval [false, true].map fun coin =>
  let run := fun (code : Machine.Masking.Code) fuel =>
    let (finish, used) := Machine.Masking.simulate code coin fuel
      (Machine.Masking.initial code Foundation.Symmetric.Examples.testHeader [false, false]
        [true, false] [false, true])
    (Machine.Masking.result finish, used)
  (Presented.Derivation.run substituted [.randomBit .output, .halt]).filterMap fun (i, packed) =>
    match packed with
    | ⟨.native, code⟩ => some (i, run (.native code) (time 0))
    | ⟨.masking, code⟩ => some (i, run code (G.reductionTime time 0))
    | _ => none

-- The relaxed execution budget leaves the actual number of transitions
-- and the adaptive transcript unchanged.
/-- info: [(some true, 25, [([false], [true]), ([true], [true])])] -/
#guard_msgs in
#eval (Presented.Derivation.run oracle CryptoOracle.Examples.adaptiveCode).filterMap fun (_, packed) =>
  match packed with
  | ⟨.interactive, code⟩ =>
      let (finish, used) := CryptoOracle.Interactive.simulate code
        (CryptoOracle.Examples.deterministicOracle true) false 100
        (CryptoOracle.Interactive.Configuration.initial 0 [])
      some (finish.result, used, finish.reverseTrace.reverse)
  | _ => none

noncomputable def objects : ∀ X : Object, General.SecurityObject system (machine X)
  | .plain => prgNativeObject G time
  | .masked => prgMaskingObject G (G.reductionTime time)
  | .oracleSource => runtimeObject (CryptoOracle.Examples.wholeInterface.runtime (fun _ => 25) (fun _ => 2))
  | .oracleTarget => runtimeObject (CryptoOracle.Examples.wholeInterface.runtime (fun _ => 100) (fun _ => 5))

noncomputable def retainAndMask : CertifiedBinaryReduction (objects .plain) (objects .plain) (objects .masked) where
  left := (CertifiedReduction.id (objects .plain)).toTransform
  right := PRG.transform G time true
  leftLoss := AdvantageBound.id
  rightLoss := AdvantageBound.id
  leftNegligible := AdvantageBound.id_preservesNegligible
  rightNegligible := AdvantageBound.id_preservesNegligible
  advantage_le := by intro F A n; exact le_self_add

noncomputable def signature : Signature language where
  interpret := objects
  unary := fun e => match e with
    | .relax => Interactive.reduction CryptoOracle.Examples.wholeRelax AdvantageBound.id_preservesNegligible
  unary_compiler := by intro X Y e; cases e; rfl
  binary := fun e => match e with | .retainAndMask => retainAndMask
  left_compiler := by intro X Y Z e; cases e; rfl
  right_compiler := by intro X Y Z e; cases e; rfl

def family : InstanceFamily G.encryptionGoal := fun _ => Foundation.Symmetric.Examples.testMessages

noncomputable def interpretation : Presented.Interpretation parameters signature where
  family := fun {X} _ => match X with
    | .plain => family
    | .masked => family
    | .oracleSource => fun _ => ()
    | .oracleTarget => fun _ => ()
  unary := by
    intro X Y r _
    induction r with
    | identity => rfl
    | primitive e => cases e; rfl
    | seq r s hr hs =>
      change _ = (s.eval signature).reduction.mapFamily ((r.eval signature).reduction.mapFamily _)
      rw [← hr, ← hs]
  left := by intro X Y Z e _; cases e; rfl
  right := by intro X Y Z e _; cases e; rfl

noncomputable def sourceWitness : (objects .plain).Witness family (fun _ _ => Foundation.Probability.sampleBit) :=
  PRG.nativeWitness (Foundation.Symmetric.Examples.randomWitness G family)

/-- The source and both targets are concretely inhabited. -/
example : (objects .plain).adversaries.admissible family (fun _ _ => Foundation.Probability.sampleBit) :=
  sourceWitness.admissible

example : (retainAndMask.right.mapWitness family _ sourceWitness).code =
    .masked true [.randomBit .output, .halt] := rfl

example : (objects .masked).execution.ExecutesWithin family
    (.masked true [.randomBit .output, .halt]) () :=
  retainAndMask.right.compiler_executes family _ sourceWitness

theorem mixed_sound (h : (interpretation.context mixedContext).Valid) :
    (objects .plain).Secure family := interpretation.sound mixed h

theorem mixed_extract (code : Machine.Program) :
    (interpretation.tree mixed).extract.map (fun leaf => (leaf.index.val, (leaf.emitted code).2)) =
      [(0, ⟨Kind.native, code⟩), (1, ⟨Kind.masking, .masked true code⟩)] :=
  (interpretation.extract_emitted mixed code).trans (mixed_run code)

noncomputable def oracleWitness : (objects .oracleSource).Witness
    (fun _ => ()) (fun _ => CryptoOracle.Examples.adaptive) :=
  Interactive.runtimeWitness CryptoOracle.Examples.adaptiveWholeWitness

example : ((signature.unary Unary.relax).mapWitness _ _ oracleWitness).code =
    CryptoOracle.Examples.adaptiveCode := rfl

example : (objects .oracleTarget).execution.ExecutesWithin (fun _ => ())
    CryptoOracle.Examples.adaptiveCode () :=
  (signature.unary Unary.relax).toTransform.compiler_executes _ _ oracleWitness

end CryptoLogic.General.Examples
