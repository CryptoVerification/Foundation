import Foundation.Crypto.Logic.General.Backends
import Foundation.Crypto.Logic.Presented.Category
import Foundation.Crypto.Semantics.Security.ThreeGames
import Mathlib.Data.List.OfFn

/-! Fixed finite hybrids. A single presented proof supplies the executable
plan, the quantitative bound, and a native execution witness for each
adjacent edge. The games are parameters only of the interpretation. -/
namespace CryptoLogic.General.FiniteHybrid

open Backends Foundation.Probability
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

abbrev Object := Nat × Nat

inductive Binary : Object → Object → Object → Type where
  | split (i j k : Nat) : Binary (i, k) (i, j) (j, k)

abbrev language : Language system where
  Object := Object
  machine := fun _ => Kind.native
  Unary := fun _ _ => PEmpty
  unaryCompiler := fun p => nomatch p
  Binary := Binary
  binaryCompilers := fun _ =>
    (.primitive (.native .identity), .primitive (.native .identity))

abbrev parameters : Presented.Parameters language where
  Family := fun _ => Unit
  unary := fun _ _ => ()
  left := fun _ _ => ()
  right := fun _ _ => ()

abbrev context (count : Nat) : Presented.Context parameters where
  length := count
  claim i := ⟨(i.val, i.val + 1), ()⟩

/-- Build the initial segment of a fixed list of adjacent premises. -/
def partialProof (count : Nat) : (length : Nat) → length + 1 ≤ count →
    Presented.Derivation parameters (context count) (0, length + 1) ()
  | 0, _ => Foundation.Logic.Derivation.hypothesis
      (T := Presented.presentation parameters) (Γ := context count)
      ⟨0, by change 0 < count; omega⟩
  | length + 1, _ =>
      Presented.Derivation.binary (P := parameters) (Γ := context count)
        (Binary.split 0 (length + 1) (length + 1 + 1)) ()
        (partialProof count length (by omega))
        (Foundation.Logic.Derivation.hypothesis (T := Presented.presentation parameters)
          (Γ := context count) ⟨length + 1, by change length + 1 < count; omega⟩)

/-- A chain with `length + 1` edges and those exact context positions. -/
def proof (length : Nat) : Presented.Derivation parameters (context (length + 1)) (0, length + 1) () :=
  partialProof (length + 1) length le_rfl

theorem partial_run (count length : Nat) (h : length + 1 ≤ count) (code : Machine.Program) :
    Presented.Derivation.run (partialProof count length h) code =
      (List.range (length + 1)).map (fun i => (i, (⟨Kind.native, code⟩ : Sigma system.Code))) := by
  induction length with
  | zero => rfl
  | succ length ih =>
      unfold Presented.Derivation.run at ih ⊢
      change (((Presented.Derivation.plan (partialProof count length _)).run code) ++
        [((⟨length + 1, by omega⟩ : Fin count), (⟨Kind.native, code⟩ : Sigma system.Code))]).map
        (fun (i, packed) => (i.val, packed)) = _
      rw [List.map_append, ih]
      conv_rhs => rw [List.range_succ, List.map_append]
      rfl

theorem run (length : Nat) (code : Machine.Program) :
    Presented.Derivation.run (proof length) code =
      (List.range (length + 1)).map (fun i => (i, (⟨Kind.native, code⟩ : Sigma system.Code))) :=
  partial_run _ _ le_rfl code

noncomputable def signature (games : Nat → ThreeGames.Game) : Signature language where
  interpret := fun x => nativeObject (ThreeGames.object (games x.1) (games x.2))
  unary := fun p => nomatch p
  unary_compiler := fun p => nomatch p
  binary := fun e => match e with
    | .split i j k => Native.binary (ThreeGames.reduction (games i) (games j) (games k))
  left_compiler := by intro X Y Z e; cases e; rfl
  right_compiler := by intro X Y Z e; cases e; rfl

noncomputable def interpretation (games : Nat → ThreeGames.Game) :
    Presented.Interpretation parameters (signature games) where
  family := fun _ _ => ()
  unary := by
    intro X Y r _
    induction r with
    | identity => rfl
    | primitive p => nomatch p
    | seq => rfl
  left := by intros; rfl
  right := by intros; rfl

variable (games : Nat → ThreeGames.Game)

theorem partial_loss (count length : Nat) (h : length + 1 ≤ count)
    (ε : Fin count → Nat → ℝ≥0∞) (n : Nat) :
    ((interpretation games).loss (partialProof count length h)).eval ε n =
      ∑ i : Fin (length + 1), ε ⟨i.val, by omega⟩ n := by
  induction length with
  | zero =>
      rw [Fin.sum_univ_one]
      rfl
  | succ length ih =>
      change ((interpretation games).loss (partialProof count length _)).eval ε n +
        ε ⟨length + 1, _⟩ n = _
      rw [ih]
      symm
      rw [Fin.sum_univ_castSucc]
      rfl

theorem loss (length : Nat) (ε : Fin (length + 1) → Nat → ℝ≥0∞) (n : Nat) :
    ((interpretation games).loss (proof length)).eval ε n = ∑ i, ε i n :=
  partial_loss games _ length le_rfl ε n

theorem bounded (length : Nat) (ε : Fin (length + 1) → Nat → ℝ≥0∞)
    (hε : ∀ i, (nativeObject (ThreeGames.object (games i.val) (games (i.val + 1)))).Bounded
      (fun _ => ()) (ε i)) :
    (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Bounded
      (fun _ => ()) (fun n => ∑ i, ε i n) := by
  have hb := (interpretation games).map_bounded (proof length).arrow ε hε 0
  change (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Bounded
    (fun _ => ()) (fun n => ((interpretation games).loss
      (Foundation.Logic.Polygraph.Cell.forest (proof length).arrow 0)).eval ε n) at hb
  simpa only [Foundation.Logic.Derivation.forest_arrow, loss] using hb

theorem secure (length : Nat)
    (h : ∀ i : Fin (length + 1),
      (nativeObject (ThreeGames.object (games i.val) (games (i.val + 1)))).Secure (fun _ => ())) :
    (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Secure (fun _ => ()) :=
  (interpretation games).map_secure (proof length).arrow h 0

/-- With zero edges the endpoint comparison is reflexivity. -/
theorem bounded_zero (game : ThreeGames.Game) :
    (nativeObject (ThreeGames.object game game)).Bounded (fun _ => ()) (fun _ => 0) := by
  intro A hA n
  simp [advantageProfile, nativeObject, ThreeGames.object, ThreeGames.goal,
    CryptoLogic.SecurityObject.ppt, probabilityGap]

theorem bounded_uniform (length : Nat) (ε : Nat → ℝ≥0∞)
    (hε : ∀ i : Fin (length + 1),
      (nativeObject (ThreeGames.object (games i.val) (games (i.val + 1)))).Bounded
        (fun _ => ()) ε) :
    (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Bounded
      (fun _ => ()) (fun n => (length + 1 : Nat) * ε n) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    bounded games length (fun _ => ε) hε

/-- The certificate on a particular edge, with its original hypothesis
index. The identity transformation preserves the program and budget. -/
noncomputable def edge (last count : Nat) (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games last))).Witness (fun _ => ()) A)
    (i : Fin count) : CertifiedOutput ((interpretation games).context (context count)) :=
  ⟨i, A, (Native.transform (ThreeGames.branch (games 0) (games last)
    (games i.val) (games (i.val + 1)))).mapWitness (fun _ => ()) A W⟩

private theorem binary_outputs {K : CodeSystem} {L : Language K} {S : Signature L}
    {Γ : Context S} {X Y Z} (e : L.Binary X Y Z) (F)
    (left : Tree S Γ Y ((S.binary e).left.transform.mapFamily F))
    (right : Tree S Γ Z ((S.binary e).right.transform.mapFamily F))
    (A) (W : (S.interpret X).Witness F A) :
    (Tree.binary e F left right).extract.map (fun leaf => leaf.runWitness A W) =
      left.extract.map (fun leaf => leaf.runWitness _ ((S.binary e).left.mapWitness F A W)) ++
      right.extract.map (fun leaf => leaf.runWitness _ ((S.binary e).right.mapWitness F A W)) := by
  rw [Tree.extract, List.map_append, List.map_map, List.map_map]
  rfl

theorem partial_edges (count length : Nat) (h : length + 1 ≤ count) (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Witness
      (fun _ => ()) A) :
    (interpretation games).runWitnesses (partialProof count length h) A W =
      List.ofFn (fun i : Fin (length + 1) => edge games (length + 1) count A W
        ⟨i.val, by omega⟩) := by
  induction length with
  | zero => rfl
  | succ length ih =>
      let e := Binary.split 0 (length + 1) (length + 1 + 1)
      let prev := ((signature games).binary e).left.mapWitness (fun _ => ()) A W
      rw [List.ofFn_succ', List.concat_eq_append]
      refine (binary_outputs (S := signature games)
        (Γ := (interpretation games).context (context count)) e (fun _ => ())
        ((interpretation games).tree (partialProof count length (by omega)))
        (.hypothesis ⟨length + 1, by change length + 1 < count; omega⟩) A W).trans ?_
      exact congrArg (fun xs => xs ++ [edge games (length + 1 + 1) count A W
        ⟨length + 1, by omega⟩]) (ih (by omega) A prev)

/-- The extracted list contains the full certificates of the adjacent
edges in order. No projection to a list of program names is needed. -/
theorem witnesses_edges (length : Nat) (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Witness
      (fun _ => ()) A) :
    (interpretation games).runWitnesses (proof length) A W =
      List.ofFn (edge games (length + 1) (length + 1) A W) :=
  partial_edges games _ length le_rfl A W

/-- The sum uses the budget carried by each extracted witness. -/
theorem witnesses_budget (length : Nat) (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Witness
      (fun _ => ()) A) (size : Nat) :
    (((interpretation games).runWitnesses (proof length) A W).map
      (fun out => out.witness.resources size)).sum = (length + 1) * W.resources size := by
  rw [witnesses_edges, List.map_ofFn]
  change (List.ofFn fun _ : Fin (length + 1) => W.resources size).sum = _
  simp [Nat.add_mul, Nat.add_comm]

theorem emitted_halts (length : Nat) (A)
    (W : (nativeObject (ThreeGames.object (games 0)
      (games (length + 1)))).Witness (fun _ => ()) A)
    (entry : Nat × Sigma system.Code)
    (he : entry ∈ Presented.Derivation.run (proof length) W.code) (input : List Bool) :
    ∃ i, i < length + 1 ∧ entry = (i, ⟨Kind.native, W.code⟩) ∧
      Machine.HaltsWithin W.code input (W.resources input.length) := by
  rw [run, List.mem_map] at he
  obtain ⟨i, hi, rfl⟩ := he
  exact ⟨i, List.mem_range.mp hi, rfl, W.executes.2 input⟩

/-- Sum the separate execution budgets for all emitted programs. -/
theorem total_budget (length : Nat) (code : Machine.Program) (budget : Nat → Nat) (size : Nat) :
    ((Presented.Derivation.run (proof length) code).map (fun _ => budget size)).sum =
      (length + 1) * budget size := by
  rw [run, List.map_map]
  change ((List.range (length + 1)).map (fun _ : Nat => budget size)).sum = _
  simp

end CryptoLogic.General.FiniteHybrid
