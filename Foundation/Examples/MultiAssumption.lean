import Foundation.Crypto.Logic.General.Backends
import Foundation.Crypto.Logic.Presented.Category
import Foundation.Crypto.Semantics.Security.ThreeGames
import Foundation.Examples.MachinePPT

/-! A proof of the three-game inequality with two independently indexed
premises. Compilation is the contravariant list-valued functor on contexts.
The same finite proof works for every choice of the three experiments. -/
namespace CryptoLogic.MultiExamples

open Machine Machine.Examples Foundation.Probability CategoryTheory
open General.Backends
open Foundation.Logic.Polygraph (Cell)
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

inductive Object where
  | endpoint | left | right
  deriving DecidableEq, Repr

inductive Unary : Object → Object → Type where
  | append (X) : Unary X X

inductive Binary : Object → Object → Object → Type where
  | hybrid : Binary .endpoint .left .right
  | repeatEndpoint : Binary .endpoint .endpoint .endpoint

abbrev language : General.Language system where
  Object := Object
  machine := fun _ => Kind.native
  Unary := Unary
  unaryCompiler := fun _ => .primitive (.native (.suffix [.halt]))
  Binary := Binary
  binaryCompilers := fun e => match e with
    | .hybrid => (.primitive (.native .identity), .primitive (.native .identity))
    | .repeatEndpoint =>
        (.primitive (.native (.suffix [.halt])), .primitive (.native (.constant [.halt])))

abbrev parameters : Presented.Parameters language where
  Family := fun _ => Unit
  unary := fun _ _ => ()
  left := fun _ _ => ()
  right := fun _ _ => ()

abbrev context : Presented.Context parameters where
  length := 2
  claim := Fin.cases ⟨Object.left, ()⟩ (fun _ => ⟨Object.right, ()⟩)

/-- Append a halt on the right branch. No game or interpretation occurs
in the input to the compiler. -/
def hybrid : Presented.Derivation parameters context Object.endpoint () :=
  Presented.Derivation.binary (P := parameters) (Γ := context) Binary.hybrid ()
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := context) 0)
    (Presented.Derivation.transport (P := parameters) (Γ := context)
      (.primitive (Unary.append .right)) ()
      (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := context) 1))

def replaceRight : context ⟶ context :=
  Cell.ofForest (Fin.cases
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := context) 0)
    (fun _ => Presented.Derivation.transport (P := parameters) (Γ := context)
      (.primitive (Unary.append .right)) ()
      (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := context) 1)))

abbrev copies (n : Nat) : Presented.Context parameters where
  length := n
  claim _ := ⟨Object.endpoint, ()⟩

def repeated : Presented.Derivation parameters (copies 2) Object.endpoint () :=
  Presented.Derivation.binary (P := parameters) (Γ := copies 2) Binary.repeatEndpoint ()
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := copies 2) 0)
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := copies 2) 1)

def share : copies 1 ⟶ copies 2 :=
  Cell.ofForest fun _ => Presented.Derivation.transport (P := parameters) (Γ := copies 1)
    (.primitive (Unary.append .endpoint)) ()
    (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters) (Γ := copies 1) 0)

variable {Γ Δ Θ : Presented.Context parameters}

/-- Native code at every position allows us to expose the dependent
outputs of the functor directly as pairs of indices and bit programs. -/
def emit (f : Γ ⟶ Δ) (i : Fin Δ.length) (p : Program) : List (Fin Γ.length × Program) :=
  ((Presented.programs parameters).map f.op ⟨i, p⟩).map fun out => (out.1, out.2)

theorem emit_comp (f : Γ ⟶ Δ) (g : Δ ⟶ Θ) (i : Fin Θ.length) (p : Program) :
    emit (f ≫ g) i p = (emit g i p).flatMap fun out => emit f out.1 out.2 := by
  unfold emit
  rw [op_comp, Functor.map_comp]
  change List.map _ (List.flatMap _ _) = _
  rw [List.map_flatMap, List.flatMap_map]
  rfl

theorem emit_proof {X : Object} (d : Presented.Derivation parameters Γ X ()) (p : Program) :
    emit d.arrow 0 p = ((Presented.Derivation.plan d).emit p).map (fun x => (x.1, x.2)) := by
  change ((Presented.Derivation.plan (Cell.forest d.arrow 0)).emit p).map _ = _
  rw [Foundation.Logic.Derivation.forest_arrow]
  rfl

theorem hybrid_run (p : Program) : emit hybrid.arrow 0 p = [(0, p), (1, p ++ [.halt])] := by
  rw [emit_proof]
  rfl

theorem replaced_run (p : Program) :
    emit (replaceRight ≫ hybrid.arrow) 0 p = [(0, p), (1, p ++ [.halt, .halt])] := by
  rw [emit_comp, hybrid_run]
  simp only [emit, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change ((Presented.Derivation.plan (Cell.forest replaceRight 0)).emit p).map _ ++
    ((Presented.Derivation.plan (Cell.forest replaceRight 1)).emit (p ++ [.halt])).map _ = _
  rw [replaceRight, Cell.forest_ofForest]
  exact congrArg (fun q : Program => [((0 : Fin 2), p), (1, q)]) (List.append_assoc p [.halt] [.halt])

theorem repeated_run (p : Program) :
    emit (share ≫ repeated.arrow) 0 p = [(0, p ++ [.halt, .halt]), (0, [.halt, .halt])] := by
  rw [emit_comp, emit_proof]
  change emit share 0 (p ++ [.halt]) ++ (emit share 1 [.halt] ++ []) = _
  simp only [emit, List.append_nil]
  change ((Presented.Derivation.plan (Cell.forest share 0)).emit (p ++ [.halt])).map _ ++
    ((Presented.Derivation.plan (Cell.forest share 1)).emit [.halt]).map _ = _
  rw [share, Cell.forest_ofForest]
  exact congrArg (fun q : Program => [((0 : Fin 1), q), (0, [.halt, .halt])])
    (List.append_assoc p [.halt] [.halt])

#guard emit hybrid.arrow 0 randomOutputBit ==
  [(0, randomOutputBit), (1, randomOutputBit ++ [.halt])]
#guard emit (replaceRight ≫ hybrid.arrow) 0 randomOutputBit ==
  [(0, randomOutputBit), (1, randomOutputBit ++ [.halt, .halt])]
#guard emit (share ≫ repeated.arrow) 0 randomOutputBit ==
  [(0, randomOutputBit ++ [.halt, .halt]), (0, [.halt, .halt])]



/-- A single program on all framed bit challenges has a witness for any
pair of games, with the exact source time bound. -/
def inputSize (g h : ThreeGames.Game) (F : InstanceFamily (ThreeGames.goal g h)) :
    (ThreeGames.interface g h).InputSizeBound F where
  limit n := n + 5
  length_le := by
    intro n request
    rw [MachineAdversaryInterface.machineInput_length]
    simp [ThreeGames.interface, FiniteBitEncoding.unit, FiniteBitEncoding.bool]

noncomputable def programWitness (g h : ThreeGames.Game) (F : InstanceFamily (ThreeGames.goal g h))
    (p : BoundedProgram) :
    (nativeObject (ThreeGames.object g h)).Witness F
      ((ThreeGames.interface g h).realizeFamily F p.program p.budget) :=
  ⟨p.program, p.budget, ⟨p.polynomial, p.halts⟩, rfl,
    ⟨p.program, p.budget, inputSize g h F, p.polynomial, p.halts,
      PolynomiallyBounded.id.add (PolynomiallyBounded.const 5), rfl⟩⟩

noncomputable def appendCertificate (g h : ThreeGames.Game) :
    CertifiedReduction (ThreeGames.object g h) (ThreeGames.object g h) :=
  { CertifiedReduction.id (ThreeGames.object g h) with
    compiler := .suffix [.halt]
    halts := fun p input => (haltsWithin_append_halt_iff _ _ _).2 (p.halts input)
    realizes := by
      intro F A p hr
      change (ThreeGames.interface g h).realizeFamily F (p.program ++ [.halt]) p.budget = A
      rw [MachineAdversaryInterface.realizeFamily_append_halt]
      exact hr }

def haltProgram : BoundedProgram :=
  ⟨[.halt], fun _ => 1, PolynomiallyBounded.const 1, haltInstruction_haltsWithin⟩

/-- The second occurrence deliberately uses a different distinguisher.
The first occurrence alone already supplies the necessary advantage. -/
noncomputable def repeatedCertificate (g h : ThreeGames.Game) :
    General.CertifiedBinaryReduction (nativeObject (ThreeGames.object g h))
      (nativeObject (ThreeGames.object g h)) (nativeObject (ThreeGames.object g h)) where
  left := (Native.reduction (appendCertificate g h)).toTransform
  right := {
    transform := {
      mapInstance := fun I => I
      reduce := fun {n} I _ => (ThreeGames.interface g h).responseWithin [.halt] (fun _ => 1) n I }
    compiler := .primitive (.native (.constant [.halt]))
    mapWitness := fun F _ _ => programWitness g h F haltProgram
    code_eq := fun _ _ _ => rfl }
  leftLoss := AdvantageBound.id
  rightLoss := AdvantageBound.id
  leftNegligible := AdvantageBound.id_preservesNegligible
  rightNegligible := AdvantageBound.id_preservesNegligible
  advantage_le := fun _ _ _ => le_self_add

section Interpretation
variable (g₀ g₁ g₂ : ThreeGames.Game)

def startGame (g₀ g₁ : ThreeGames.Game) : Object → ThreeGames.Game
  | .right => g₁
  | _ => g₀

def finishGame (g₁ g₂ : ThreeGames.Game) : Object → ThreeGames.Game
  | .left => g₁
  | _ => g₂

noncomputable def model : General.Signature language where
  interpret := fun X => nativeObject (ThreeGames.object (startGame g₀ g₁ X) (finishGame g₁ g₂ X))
  unary := by
    intro X Y e
    cases e
    exact Native.reduction (appendCertificate (startGame g₀ g₁ X) (finishGame g₁ g₂ X))
  unary_compiler := by intro X Y e; cases e; rfl
  binary := by
    intro X Y Z e
    cases e with
    | hybrid => exact Native.binary (ThreeGames.reduction g₀ g₁ g₂)
    | repeatEndpoint => exact repeatedCertificate g₀ g₂
  left_compiler := by intro X Y Z e; cases e <;> rfl
  right_compiler := by intro X Y Z e; cases e <;> rfl

noncomputable def interpretation : Presented.Interpretation parameters (model g₀ g₁ g₂) where
  family := fun _ _ => ()
  unary := by
    intro X Y r F
    induction r with
    | identity => rfl
    | primitive e => cases e; rfl
    | seq first second hf hs =>
        change _ = (second.eval (model g₀ g₁ g₂)).reduction.mapFamily
          ((first.eval (model g₀ g₁ g₂)).reduction.mapFamily _)
        rw [← hf (), ← hs ()]
  left := by intro X Y Z e _; cases e <;> rfl
  right := by intro X Y Z e _; cases e <;> rfl

theorem hybrid_secure
    (left : (nativeObject (ThreeGames.object g₀ g₁)).Secure (fun _ => ()))
    (right : (nativeObject (ThreeGames.object g₁ g₂)).Secure (fun _ => ())) :
    (nativeObject (ThreeGames.object g₀ g₂)).Secure (fun _ => ()) := by
  refine (interpretation g₀ g₁ g₂).map_secure hybrid.arrow ?_ 0
  rintro ⟨i, hi⟩
  change i < 2 at hi
  rcases i with _ | _ | i
  · exact left
  · exact right
  · omega

theorem hybrid_loss (ε : Fin 2 → Nat → ℝ≥0∞) :
    (interpretation g₀ g₁ g₂).bounds.map hybrid.arrow ε 0 = fun n => ε 0 n + ε 1 n := by
  funext n
  change ((interpretation g₀ g₁ g₂).loss (Cell.forest hybrid.arrow 0)).eval ε n = _
  rw [Foundation.Logic.Derivation.forest_arrow]
  rfl

theorem hybrid_bounded (ε : Fin 2 → Nat → ℝ≥0∞)
    (left : (nativeObject (ThreeGames.object g₀ g₁)).Bounded (fun _ => ()) (ε 0))
    (right : (nativeObject (ThreeGames.object g₁ g₂)).Bounded (fun _ => ()) (ε 1)) :
    (nativeObject (ThreeGames.object g₀ g₂)).Bounded (fun _ => ()) (fun n => ε 0 n + ε 1 n) := by
  rw [← hybrid_loss g₀ g₁ g₂ ε]
  refine (interpretation g₀ g₁ g₂).map_bounded hybrid.arrow ε ?_ 0
  rintro ⟨i, hi⟩
  change i < 2 at hi
  rcases i with _ | _ | i
  · exact left
  · exact right
  · omega

theorem hybrid_extract :
    ((interpretation g₀ g₁ g₂).tree hybrid).extract.map (fun leaf => leaf.index.val) = [0, 1] := rfl

theorem repeated_loss (ε : Fin 1 → Nat → ℝ≥0∞) (n : Nat) :
    ((interpretation g₀ g₁ g₂).loss (repeated.substitute share.forest)).eval ε n =
      2 * ε 0 n := by
  rw [share, Cell.forest_ofForest, two_mul]
  rfl

/-- Both certificate occurrences carry the original all-input bound.
The suffix changes only the second emitted program. -/
theorem hybrid_resources (p : BoundedProgram) (m : Nat) :
    ((interpretation g₀ g₁ g₂).runWitnesses hybrid _
      (programWitness g₀ g₂ (fun _ => ()) p)).map
        (fun out => (out.index.val, out.witness.code, out.witness.resources m)) =
      [(0, p.program, p.budget m), (1, p.program ++ [.halt], p.budget m)] := rfl

/-- Sharing the target index preserves distinct programs and their
individual time certificates, even when the first budget depends on m. -/
theorem shared_resources (p : BoundedProgram) (m : Nat) :
    ((interpretation g₀ g₁ g₂).runWitnesses (repeated.substitute share.forest) _
      (programWitness g₀ g₂ (fun _ => ()) p)).map
        (fun out => (out.index.val, out.witness.code, out.witness.resources m)) =
      [(0, p.program ++ [.halt, .halt], p.budget m), (0, [.halt, .halt], 1)] := by
  rw [share, Cell.forest_ofForest]
  rw [show p.program ++ [.halt, .halt] = (p.program ++ [.halt]) ++ [.halt] from
    (List.append_assoc p.program [.halt] [.halt]).symm]
  rfl

theorem leaf_halts (p : BoundedProgram) (input : List Bool)
    (leaf : General.BranchLeaf ((interpretation g₀ g₁ g₂).context context)
      Object.endpoint (fun _ => ())) :
    HaltsWithin (leaf.transform.compiler.run p.program) input
      ((leaf.transform.mapWitness _ _ (programWitness g₀ g₂ (fun _ => ()) p)).resources input.length) :=
  (leaf.compiler_executes _ (programWitness g₀ g₂ (fun _ => ()) p)).2 input

theorem leaf_realizes (p : BoundedProgram)
    (leaf : General.BranchLeaf ((interpretation g₀ g₁ g₂).context context)
      Object.endpoint (fun _ => ())) :
    let F : InstanceFamily (ThreeGames.goal g₀ g₂) := fun _ => ()
    let A := (ThreeGames.interface g₀ g₂).realizeFamily F p.program p.budget
    ((model g₀ g₁ g₂).interpret (context.claim leaf.index).object).execution.Realizes
      (leaf.transform.transform.mapFamily F) (leaf.transform.transform.mapAdversaryFamily F A)
      (leaf.transform.compiler.run p.program)
      (leaf.transform.mapWitness F A (programWitness g₀ g₂ F p)).resources :=
  leaf.compiler_realizes _ (programWitness g₀ g₂ (fun _ => ()) p)

end Interpretation

def firstGame : ThreeGames.Game := fun _ A => A false
noncomputable def middleGame : ThreeGames.Game := fun _ A => sampleBit.bind A
def lastGame : ThreeGames.Game := fun _ A => A true

def randomProgram : BoundedProgram :=
  ⟨randomOutputBit, fun _ => 2, PolynomiallyBounded.const 2, randomOutputBit_haltsWithin_any⟩

noncomputable def sourceWitness := programWitness firstGame lastGame (fun _ => ()) randomProgram

theorem two_step_hybrid (m : Nat) :
    ((interpretation firstGame middleGame lastGame).runWitnesses hybrid _ sourceWitness).map
      (fun out => (out.index.val, out.witness.code, out.witness.resources m)) =
      [(0, randomOutputBit, 2), (1, randomOutputBit ++ [.halt], 2)] :=
  hybrid_resources firstGame middleGame lastGame randomProgram m

example : (ThreeGames.goal firstGame lastGame).advantage 0 () (fun b => PMF.pure b) = 1 := by
  simp [ThreeGames.goal, firstGame, lastGame, eventProb, probabilityGap]

example : (ThreeGames.goal firstGame firstGame).advantage 0 () (fun b => PMF.pure b) = 0 := by
  simp [ThreeGames.goal, firstGame, eventProb, probabilityGap]

example : (ThreeGames.goal lastGame lastGame).advantage 0 () (fun b => PMF.pure b) = 0 := by
  simp [ThreeGames.goal, lastGame, eventProb, probabilityGap]

/- Dropping either adjacent gap could leave the endpoint gap unbounded. -/
example : ¬ probabilityGap (0 : ℝ≥0∞) 1 ≤ probabilityGap 0 0 := by simp [probabilityGap]
example : ¬ probabilityGap (0 : ℝ≥0∞) 1 ≤ probabilityGap 1 1 := by simp [probabilityGap]

end CryptoLogic.MultiExamples
