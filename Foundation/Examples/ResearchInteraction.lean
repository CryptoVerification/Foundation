module

public import Foundation.Crypto.Logic.Polygraph.ResearchGuardInteraction
meta import Foundation.Crypto.Logic.Polygraph.ResearchGuardInteraction

/-!
# Two coupled comparisons and three independent failure modes

A joint step can solve both at once. A single change normally marks
a work bit, which must be cleared to finish the lift. Variants disable
individual changes, undercharge the joint step, or disconnect the bit.
-/

@[expose] public section

namespace Foundation.Examples.ResearchInteraction
open Foundation.Logic.Polygraph
open Foundation.Logic.Polygraph.Interaction
open CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel

def tasks : Batch Bool Bool where
  tasks := {false, true}
  live := ⟨false, by decide⟩
  size i := if i then 7 else 3
  guard := id

abbrev Pair := Bool → Bool
abbrev State := Pair × Bool

def view : View State (fun _ : Bool => Bool) where
  read := Prod.fst
  pack z := (z, false)
  read_pack _ := rfl
  order := [false, true]
  covers i := by cases i <;> decide

def off : Pair := fun _ => false
def onBoth : Pair := fun _ => true

inductive Mode where
  | normal | locked | cheap | sticky
  deriving DecidableEq

inductive Move (m : Mode) : State → State → Type where
  | change (ok : m ≠ .locked) (i : Bool) (z : Pair) {a b : Bool}
      (e : (tasks.component i).Edge a b) :
      Move m (Function.update z i a, false) (Function.update z i b, decide (m ≠ .sticky))
  | reset (ok : m ≠ .sticky) (z : Pair) : Move m (z,true) (z,false)
  | both (c : tasks.Proof (fun _ => basis)) : Move m (off,false) (onBoth,false)

def coupled (m : Mode) : System Bool State where
  Edge := Move m
  needs := fun {_ _} e => match e with
    | .change _ i _ g => (tasks.component i).needs g
    | .reset .. => ∅
    | .both c => if m = .cheap then ∅ else tasks.used c
  width := fun {_ _} e => match e with
    | .change _ i _ g => (tasks.component i).width g
    | .reset .. => 0
    | .both c => if m = .cheap then 1 else tasks.peak c

variable {m : Mode}

def project (ok : m ≠ .cheap) {x y : State} (e : (coupled m).Edge x y) (i : Bool) :
    (tasks.component i).Run ((coupled m).needs e) ((coupled m).width e)
      (view.read x i) (view.read y i) := by
  cases e with
  | reset => exact .refl _
  | @change h j z a b g =>
    change (tasks.component i).Run _ _ (Function.update z j a i) (Function.update z j b i)
    by_cases eq : i = j
    · subst i
      rw [Function.update_self, Function.update_self]
      exact System.single g
    · rw [Function.update_of_ne eq, Function.update_of_ne eq]
      exact .refl _
  | both c =>
    have mem : i ∈ tasks.tasks := by cases i <;> decide
    change (tasks.component i).Run (if m = .cheap then ∅ else tasks.used c)
      (if m = .cheap then 1 else tasks.peak c) false true
    rw [if_neg ok, if_neg ok]
    refine .step ⟨⟨rfl, rfl, c i⟩, ?_, ?_⟩
    · change (if () ∈ CryptoLogic.Polygraph.MixedCircuit.PresentedCell.support (c i) then
        {tasks.guard i} else ∅) ⊆ tasks.used c
      split
      · rename_i h
        exact Finset.singleton_subset_iff.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem, h⟩, rfl⟩)
      · exact Finset.empty_subset _
    · exact Finset.le_sup (f := fun j => width (c j)) mem

def liftChange (ok : m ≠ .locked) (i : Bool) (z : Pair) {a b : Bool}
    (e : (tasks.component i).Edge a b) :
    (coupled m).Run ((tasks.component i).needs e) ((tasks.component i).width e)
      (view.pack (Function.update z i a)) (view.pack (Function.update z i b)) := by
  refine .comp (.step ⟨.change ok i z e, Finset.Subset.refl _, le_rfl⟩) ?_
  by_cases h : m = .sticky
  · subst m; exact .refl _
  · rw [decide_eq_true h]
    exact .step ⟨.reset h _, Finset.empty_subset _, Nat.zero_le _⟩

def clear (ok : m ≠ .sticky) (x : State) :
    (coupled m).Run ∅ 0 x (view.pack (view.read x)) := by
  obtain ⟨z, bit⟩ := x
  cases bit with
  | false => exact .refl _
  | true => exact .step ⟨.reset ok z, Finset.Subset.refl _, le_rfl⟩

def checks : Checks (coupled .normal) tasks.component view where
  project := project (by decide)
  lift := liftChange (by decide)
  fiber := clear (by decide)

theorem normal_exact : Exact (coupled .normal) tasks.component view := checks.exactness

theorem normal_frontier (b k : Nat) :
    (b,k) ∈ tasks.frontier ↔ Pareto (tasks.GlobalFits view (coupled .normal)) b k :=
  tasks.global_frontier view checks b k

def steps {A : Finset Bool} {k : Nat} : {x y : State} →
    (coupled .normal).Run A k x y → Nat
  | _, _, .refl _ => 0
  | _, _, .step _ => 1
  | _, _, .comp p q => steps p + steps q
  | _, _, .inv p => steps p

def test (b : Nat) : Nat × Nat × Nat :=
  let result := tasks.compileOptimal view checks b
  (result.1.card, tasks.bestWidth b, steps result.2.val)

/-- info: [(0, 9, 4), (1, 5, 4), (2, 2, 4)] -/
#guard_msgs in
#eval [0,1,2].map test


/-- Lockstep preserves agreement of the two visible coordinates. -/
def agreement (x : State) : Prop := x.1 false = x.1 true

theorem locked_preserves {A : Finset Bool} {k : Nat} {x y : State}
    (p : (coupled .locked).Run A k x y) : agreement x = agreement y := by
  apply System.preserves agreement _ p
  intro a b e
  cases e.val with
  | change ok => exact False.elim (ok rfl)
  | reset => rfl
  | both => exact propext (iff_of_true rfl rfl)

theorem locked_fails : ¬ Exact (coupled .locked) tasks.component view := by
  intro h
  let e : (tasks.component false).Edge false true :=
    ⟨rfl, rfl, direct (tasks.size false)⟩
  have eq := locked_preserves (h.checks.lift false off e)
  have bad : agreement (view.pack (Function.update off false true)) :=
    eq.mp (show agreement (view.pack (Function.update off false false)) from rfl)
  exact Bool.noConfusion (show true = false from bad)

theorem sticky_fails : ¬ Exact (coupled .sticky) tasks.component view := by
  intro h
  have p := h.checks.fiber (off, true)
  have eq : true = false := by
    apply System.preserves (S := coupled .sticky) Prod.snd _ p
    intro a b e
    cases e.val with
    | change => rfl
    | reset ok => exact False.elim (ok rfl)
    | both => rfl
  contradiction

theorem cheap_fails : ¬ Exact (coupled .cheap) tasks.component view := by
  intro h
  let c := tasks.select 2
  have run : (coupled .cheap).Run ∅ 1 (off,false) (onBoth,false) :=
    .step ⟨.both c, Finset.Subset.refl _, le_rfl⟩
  have p := h.checks.split run false
  have cell := tasks.extract false p (show false ≠ true by decide)
  have limit : 2 ≤ 1 := (lower _ cell.val).1.trans cell.property.2
  omega

/-- Despite the missing lift, the specific all-off to all-on problem
has exactly the same allowances and frontier in the locked system. -/
theorem locked_named (A : Finset Bool) (k : Nat) :
    (coupled .locked).Reach A k (Batch.beginAt view) (tasks.endAt view) ↔
      tasks.Allows A k := by
  have both : tasks.endAt view = (onBoth,false) := by
    apply congrArg view.pack
    funext i
    cases i <;> decide
  constructor
  · rintro ⟨p⟩
    apply (tasks.global_named view checks A k).mp
    refine ⟨System.expand (S := coupled .locked) (T := coupled .normal) id ?_ p⟩
    intro a b e
    cases e with
    | change ok => exact False.elim (ok rfl)
    | reset _ z => exact .step ⟨.reset (by decide) z, Finset.Subset.refl _, le_rfl⟩
    | both c => exact .step ⟨.both c, Finset.Subset.refl _, le_rfl⟩
  · rintro ⟨c, sub, cap⟩
    rw [both]
    exact ⟨.step ⟨.both c, sub, cap⟩⟩

/-- Count synchronized steps with orientation. The groupoid laws
alone preserve this count. -/
def weight {x y : State} (e : Move .normal x y) : Int :=
  match e with
  | .both _ => 1
  | _ => 0

variable {A : Finset Bool} {k : Nat}

def syncCount : {x y : State} → (coupled .normal).Run A k x y → Int
  | _, _, .refl _ => 0
  | _, _, .step e => weight e.val
  | _, _, .inv p => -syncCount p
  | _, _, .comp p q => syncCount p + syncCount q

theorem eq_count {x y : State} (e : x = y) :
    syncCount (A := A) (k := k) (x := x) (y := y) (Track.ofEq e) = 0 := by
  cases e
  rfl

def emptyBasis {x y : State} (_ _ : (coupled .normal).Run A k x y) : Type := Empty

theorem count_invariant {x y : State} {p q : (coupled .normal).Run A k x y}
    (c : Four emptyBasis p q) : syncCount p = syncCount q := by
  induction c with
  | generator g => cases g
  | _ => first | omega | simp only [syncCount]; omega

def sync (c : tasks.Proof (fun _ => basis)) :
    (coupled .normal).Run (tasks.used c) (tasks.peak c) (off,false) (onBoth,false) :=
  .step ⟨.both c, Finset.Subset.refl _, le_rfl⟩

/-- info: (1, 4, 1, 0) -/
#guard_msgs in
#eval let p := sync (tasks.select 2)
      let q := checks.serial p
      (steps p, steps q, (syncCount p, syncCount q))

/-- Reachability factors, yet replay needs an extra higher square. -/
theorem no_free_square (c : tasks.Proof (fun _ => basis)) :
    ¬ Nonempty (Four emptyBasis (sync c) (checks.serial (sync c))) := by
  rintro ⟨d⟩
  have h := count_invariant d
  have r : syncCount (checks.serial (sync c)) = 0 := by
    simp only [sync, Checks.serial, Checks.replay, Checks.assemble, view, Checks.assembleList,
      List.mem_cons, List.not_mem_nil, Bool.false_eq_true, or_self, dite_false, syncCount, eq_count]
    rfl
  rw [r] at h
  exact Int.one_ne_zero h

end Foundation.Examples.ResearchInteraction
