module

public import Foundation.Logic.Representation
public import Foundation.Logic.SharedInferenceDerivation

/-!
# Closed proof diagrams with shared subproofs

Closed proof diagrams and certificates with backward references.

The cache invariant pairs each row with a typed subderivation. This
distinguishes two uses of one row from two distinct derivations of the
same claim. The existing checker and producers are used unchanged.
-/

@[expose] public section

namespace Foundation.Logic.SharedInference

open CategoryTheory
universe j r u v

variable {T : Presentation.{j, r}} {A : T.Judgment}

/-- The premises of each rule determine all omitted judgment annotations. -/
theorem closedTree_injective (A : T.Judgment) :
    Function.Injective (@closedTree T A) := by
  suffices h : ∀ (a : T.Judgment) (d : Derivation T (Context.empty T) a)
      (b : T.Judgment) (e : Derivation T (Context.empty T) b),
      closedTree d = closedTree e → HEq d e from
    fun _ _ he => eq_of_heq (h _ _ _ _ he)
  intro a d
  induction d with
  | hypothesis i => exact Fin.elim0 i
  | apply rule children ih =>
    intro b e eq
    cases e with
    | hypothesis i => exact Fin.elim0 i
    | apply other ys =>
      obtain ⟨rfl, eq⟩ := Tree.node.inj eq
      have same : children = ys :=
        funext fun i => eq_of_heq (ih i _ _ (congrFun (List.ofFn_inj.mp eq) i))
      subst ys
      rfl

private abbrev Entry (T : Presentation.{j, r}) :=
  Σ a, Derivation T (Context.empty T) a

private def expand (x : Entry T) := closedTree x.2

private abbrev Children (r : T.Rule) :=
  ∀ i, Derivation T (Context.empty T) (T.premise r i)

private def pack {r : T.Rule} (ds : Children (T := T) r) : List (Entry T) :=
  List.ofFn fun i => ⟨_, ds i⟩

private theorem pack_injective {r : T.Rule} :
    Function.Injective (pack (T := T) (r := r)) := by
  intro ds es same
  funext i
  exact eq_of_heq (Sigma.mk.inj (congrFun (List.ofFn_inj.mp same) i)).2

private theorem unpack {r : T.Rule} (xs : List (Entry T))
    (h : xs.map Sigma.fst = List.ofFn (T.premise r)) :
    ∃ ds : Children (T := T) r, xs = pack ds := by
  induction xs using List.ofFnRec with
  | h n f =>
    rw [List.map_ofFn] at h
    have ne := congrArg List.length h
    simp only [List.length_ofFn] at ne
    subst n
    have key (i) : (f i).1 = T.premise r i := congrFun (List.ofFn_inj.mp h) i
    refine ⟨fun i => (key i) ▸ (f i).2, ?_⟩
    apply List.ofFn_inj.mpr
    funext i
    exact Sigma.ext (key i) (by simp)

private theorem get_more {α : Type u} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) (ys : List α) : (xs ++ ys)[i]? = some x :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose).trans h

private theorem gather_more {α : Type u} {xs vs : List α} {is : List Nat}
    (h : gather xs is = some vs) (ys : List α) : gather (xs ++ ys) is = some vs := by
  induction is generalizing vs with
  | nil => exact h
  | cons i is ih =>
    rw [gather] at h ⊢
    cases hi : xs[i]? with
    | none => simp [hi] at h
    | some a =>
      cases hs : gather xs is with
      | none => simp [hi, hs] at h
      | some v => rw [get_more hi, ih hs]; rw [hi, hs] at h; exact h

section Checker
variable [DecidableEq T.Judgment]

private theorem valid_iff {cache : List T.Judgment} {is : List Nat} {xs : List T.Judgment} :
    parentsValid cache is xs = true ↔ gather cache is = some xs := by
  induction is generalizing xs with
  | nil => cases xs <;> simp [parentsValid, gather]
  | cons i is ih =>
    cases xs with
    | nil =>
      change false = true ↔ _
      rw [gather]
      cases cache[i]? <;> cases gather cache is <;> simp
    | cons x xs =>
      rw [parentsValid, Bool.and_eq_true, decide_eq_true_eq, ih, gather]
      cases cache[i]? <;> cases gather cache is <;> simp

/-- The two scans are synchronized, down to the exact row and parent list. -/
private structure Good (ns : List (Node T)) (xs : List (Entry T)) : Prop where
  size : ns.length = xs.length
  check : run ns [] = some (xs.map Sigma.fst)
  eval : runValues Tree.node ns [] = some (xs.map expand)
  row : ∀ (i : Nat) (n : Node T), ns[i]? = some n →
    ∃ ds : Children (T := T) n.rule, gather xs n.parents = some (pack ds) ∧
      xs[i]? = some ⟨_, .apply n.rule ds⟩

private theorem good_empty : Good (T := T) [] [] :=
  ⟨rfl, rfl, rfl, fun i n h => by simp at h⟩

private theorem Good.push {ns : List (Node T)} {xs : List (Entry T)} (g : Good ns xs)
    {r : T.Rule} (ds : Children (T := T) r) {parents : List Nat}
    (h : gather xs parents = some (pack ds)) :
    Good (ns ++ [⟨r, parents⟩]) (xs ++ [⟨_, .apply r ds⟩]) where
  size := by simp [g.size]
  check := by
    have ok : parentsValid (xs.map Sigma.fst) parents (List.ofFn (T.premise r)) = true := by
      rw [valid_iff, gather_map, h, Option.map_some, pack, List.map_ofFn]
      rfl
    simp only [run_append, g.check, Option.bind_some, List.map_append, List.map_singleton]
    simp [run, ok]
  eval := by
    rw [runValues_append, g.eval, List.map_append, List.map_singleton]
    simp [runValues, gather_map, h, pack, List.map_ofFn, expand, closedTree, Function.comp_def]
  row := by
    intro i n hi
    by_cases lt : i < ns.length
    · rw [List.getElem?_append_left lt] at hi
      obtain ⟨cs, hc, he⟩ := g.row i n hi
      exact ⟨cs, gather_more hc _, get_more he _⟩
    · have bound := (List.getElem?_eq_some_iff.mp hi).choose
      simp only [List.length_append, List.length_singleton] at bound
      have eq : i = ns.length := by omega
      subst i
      rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hi
      have eqn : (⟨r, parents⟩ : Node T) = n := Option.some.inj hi
      subst n
      refine ⟨ds, gather_more h _, ?_⟩
      rw [g.size, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl

private theorem run_good {ns prior : List (Node T)} {xs : List (Entry T)}
    {ys : List T.Judgment} (g : Good prior xs)
    (accepted : run ns (xs.map Sigma.fst) = some ys) :
    ∃ zs, Good (prior ++ ns) zs ∧ zs.map Sigma.fst = ys := by
  induction ns generalizing prior xs with
  | nil => exact ⟨xs, by simpa, Option.some.inj accepted⟩
  | cons n ns ih =>
    rw [run] at accepted
    split at accepted
    next h =>
      rw [valid_iff, gather_map, Option.map_eq_some_iff] at h
      obtain ⟨entries, gathered, typed⟩ := h
      obtain ⟨ds, rfl⟩ := unpack entries typed
      have next := g.push ds gathered
      rw [← List.singleton_append, ← List.append_assoc]
      apply ih next
      simpa only [List.map_append, List.map_singleton] using accepted
    next => contradiction

/-- A successful check determines the entire typed derivation. -/
theorem Certificate.unique_derivation (c : Certificate T) (h : check c = some A) :
    ∃! d : Derivation T (Context.empty T) A, c.eval Tree.node = some (closedTree d) := by
  cases hr : run c.nodes [] with
  | none => simp [check, hr] at h
  | some ys =>
    obtain ⟨xs, g, rfl⟩ := run_good good_empty hr
    simp only [List.nil_append] at g
    have found : (xs.map Sigma.fst)[c.output]? = some A := by simpa [check, hr] using h
    rw [List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨⟨a, d⟩, hd, rfl⟩ := found
    have val : c.eval Tree.node = some (closedTree d) := by
      simp [Certificate.eval, g.eval, hd, expand]
    refine ⟨d, val, fun e he => ?_⟩
    exact closedTree_injective _ (Option.some.inj (he.symm.trans val))

end Checker

section Compilation
variable [DecidableEq T.Judgment] [DecidableEq T.Rule]

private theorem Good.add {ns : List (Node T)} {xs : List (Entry T)} (g : Good ns xs)
    (sharing : Bool) {r : T.Rule} (ds : Children (T := T) r) {parents : List Nat}
    (h : gather xs parents = some (pack ds)) :
    let out := if sharing then intern r parents ns else (ns.length, ns ++ [⟨r, parents⟩])
    ∃ more, Good out.2 (xs ++ more) ∧
      (xs ++ more)[out.1]? = some (⟨_, .apply r ds⟩ : Entry T) := by
  have fresh : ∃ more, Good (ns ++ [⟨r, parents⟩]) (xs ++ more) ∧
      (xs ++ more)[ns.length]? = some (⟨_, .apply r ds⟩ : Entry T) := by
    refine ⟨_, g.push ds h, ?_⟩
    rw [g.size, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  cases sharing with
  | false => exact fresh
  | true =>
    simp only [if_true, intern]
    cases found : ns.findIdx? (fun n => decide (n.rule = r ∧ n.parents = parents)) with
    | none => exact fresh
    | some i =>
      obtain ⟨lt, same, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      have eqn := of_decide_eq_true same
      obtain ⟨es, he, hi⟩ := g.row i ⟨r, parents⟩
        (List.getElem?_eq_some_iff.mpr ⟨lt, by rw [← eqn.1, ← eqn.2]⟩)
      have eq : es = ds := pack_injective (Option.some.inj (he.symm.trans h))
      subst es
      refine ⟨[], ?_⟩
      simpa using And.intro g hi

private def step (sharing : Bool) (fuel : Nat) (state : List Nat × List (Node T))
    (child : Tree T.Rule) : Option (List Nat × List (Node T)) := do
  let (i, ns) ← compileFuel sharing fuel child state.2
  pure (state.1 ++ [i], ns)

private def Compiles (sharing : Bool) (fuel : Nat) (x : Entry T) : Prop :=
  ∀ {ns : List (Node T)} {xs : List (Entry T)}, Good ns xs →
    ∃ (i : Nat) (ns' : List (Node T)) (more : List (Entry T)),
      compileFuel sharing fuel (expand x) ns = some (i, ns') ∧
      Good ns' (xs ++ more) ∧ (xs ++ more)[i]? = some x

private theorem fold_children {sharing : Bool} {fuel : Nat} (cs : List (Entry T))
    (ih : ∀ x ∈ cs, Compiles sharing fuel x)
    {ns : List (Node T)} {xs : List (Entry T)} (g : Good ns xs) (acc : List Nat) :
    ∃ (is : List Nat) (ns' : List (Node T)) (more : List (Entry T)),
      (cs.map expand).foldlM (step sharing fuel) (acc, ns) = some (acc ++ is, ns') ∧
      Good ns' (xs ++ more) ∧ gather (xs ++ more) is = some cs := by
  induction cs generalizing ns xs acc with
  | nil => exact ⟨[], ns, [], by simp [g, gather]⟩
  | cons x cs rest =>
    obtain ⟨i, next, front, h, ok, lookup⟩ := ih x List.mem_cons_self g
    obtain ⟨is, last, tail, hk, ok', collected⟩ :=
      rest (fun y hy => ih y (List.mem_cons_of_mem _ hy)) ok (acc ++ [i])
    refine ⟨i :: is, last, front ++ tail, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.foldlM_cons]
      have hs : step sharing fuel (acc, ns) (expand x) = some (acc ++ [i], next) := by
        simp [step, h]
      rw [hs]
      simpa [List.append_assoc] using hk
    · rw [← List.append_assoc]; exact ok'
    · rw [← List.append_assoc, gather, get_more lookup, collected]
      rfl

private theorem element_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons m xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with eq | mem
    · omega
    · exact Nat.le_add_left _ _ |>.trans' (ih mem)

private theorem compile_closed (sharing : Bool) (fuel : Nat)
    (x : Entry T) (enough : (expand x).nodeCount < fuel) :
    Compiles sharing fuel x := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨a, d⟩ := x
    cases d with
    | hypothesis i => exact Fin.elim0 i
    | apply r ds =>
      have tree : expand (T := T) ⟨_, .apply r ds⟩ = .node r ((pack ds).map expand) := by
        rw [pack, List.map_ofFn]; rfl
      rw [tree, Tree.nodeCount] at enough
      have all : ∀ x ∈ pack ds, Compiles sharing fuel x := by
        intro x hx
        apply ih
        have le := element_le_sum
          (List.mem_map_of_mem (f := Tree.nodeCount) (List.mem_map_of_mem (f := expand) hx))
        omega
      intro ns xs g
      obtain ⟨parents, next, front, fold, good, gathered⟩ := fold_children _ all g []
      obtain ⟨tail, ok, lookup⟩ := good.add sharing ds gathered
      let output := if sharing then intern r parents next
        else (next.length, next ++ [⟨r, parents⟩])
      refine ⟨output.1, output.2, front ++ tail, ?_, ?_, ?_⟩
      · rw [tree, compileFuel]
        change ((List.foldlM (step sharing fuel) ([], ns) ((pack ds).map expand)).bind
          fun p => some (if sharing then intern r p.1 p.2 else (p.2.length, p.2 ++ [⟨r, p.1⟩]))) =
          some (output.1, output.2)
        rw [fold]
        rfl
      · rw [← List.append_assoc]; exact ok
      · rw [← List.append_assoc]; exact lookup

/-- Both producers succeed on closed derivations. The size bound supplies
enough fuel even without interning, and the checker accepts their exact
endpoint. -/
theorem compile_closed_correct (sharing : Bool) (d : Derivation T (Context.empty T) A) :
    ∃ c : Certificate T,
      (if sharing then compile (closedTree d) else compileUnshared (closedTree d)) = some c ∧
      check c = some A ∧ c.eval Tree.node = some (closedTree d) := by
  obtain ⟨i, ns, xs, built, g, out⟩ :=
    compile_closed sharing ((closedTree d).nodeCount + 1) (T := T) ⟨_, d⟩
      (Nat.lt_succ_self _) good_empty
  simp only [List.nil_append] at g out
  change compileFuel sharing ((closedTree d).nodeCount + 1) (closedTree d) [] = _ at built
  refine ⟨⟨ns, i⟩, ?_, ?_, ?_⟩
  · cases sharing <;> simp [compile, compileUnshared, built]
  · simp [check, g.check, out]
  · simp [Certificate.eval, g.eval, out, expand]

theorem compileChecked_closed (d : Derivation T (Context.empty T) A) :
    ∃ c : Certificate T, compileChecked (closedTree d) A = some c ∧
      c.eval Tree.node = some (closedTree d) := by
  obtain ⟨c, built, ok, ev⟩ := compile_closed_correct true d
  exact ⟨c, by simp [compileChecked, show compile (closedTree d) = some c from built, ok], ev⟩

end Compilation

/-- A single carrier and a list operation can also be used by the raw DAG
evaluator. For dependent carriers use the model action of the decoded arrow. -/
def operationModel {α : Type u} (op : T.Rule → List α → α) : Model T where
  Carrier _ := α
  operation r ds := op r (List.ofFn ds)

def Tree.fold {R : Type r} {α : Type u} (op : R → List α → α) : Tree R → α
  | .node r children => op r (children.map (Tree.fold op))

theorem fold_closedTree {α : Type u} (op : T.Rule → List α → α)
    (d : Derivation T (Context.empty T) A) (e : (operationModel (T :=
          T) op).Env (Context.empty T)) :
    (closedTree d).fold op = d.eval (operationModel op) e := by
  induction d with
  | hypothesis i => exact Fin.elim0 i
  | apply r ds ih =>
    rw [closedTree, Tree.fold, List.map_ofFn]
    exact congrArg (op r) (congrArg List.ofFn (funext ih))

/-- A certificate that passes the original Boolean checker at the requested
output. The data may include unused nodes and repeated references. -/
structure Accepted (T : Presentation.{j, r}) [DecidableEq T.Judgment] (A : T.Judgment) where
  data : Certificate T
  valid : check data = some A

namespace Accepted

variable [DecidableEq T.Judgment]
noncomputable section

def proof (c : Accepted T A) : Derivation T (Context.empty T) A :=
  Classical.choose (c.data.unique_derivation c.valid).exists

theorem expands (c : Accepted T A) : c.data.eval Tree.node = some (closedTree c.proof) :=
  Classical.choose_spec (c.data.unique_derivation c.valid).exists

def arrow (c : Accepted T A) : Context.empty T ⟶ Context.singleton A := c.proof.arrow

/-- For every raw value algebra the direct scan agrees with the interpretation
of the decoded proof diagram, including the order of repeated premises. -/
theorem eval_arrow (c : Accepted T A) {α : Type u} (op : T.Rule → List α → α)
    (e : (operationModel (T := T) op).Env (Context.empty T)) :
    c.data.eval op =
      some (((operationModel op).semantics.map c.arrow (PLift.up e)).down 0) := by
  rw [c.data.eval_map Tree.node op (Tree.fold op) (by intro r xs; rw [Tree.fold]), c.expands,
    Option.map_some, fold_closedTree op _ e]
  exact congrArg some (c.proof.denote_eq_map (operationModel op) e)

def action (c : Accepted T A) :
    (Context.empty T).environments ⟶ (Context.singleton (T := T) A).environments :=
  Context.action c.arrow

theorem action_eq_iff (c d : Accepted T A) :
    c.action = d.action ↔ c.data.eval Tree.node = d.data.eval Tree.node := by
  rw [c.expands, d.expands, Option.some.injEq, (closedTree_injective A).eq_iff]
  constructor
  · intro h
    exact (Derivation.arrowEquiv _ _).injective (Context.action_injective _ _ h)
  · intro h
    unfold action arrow
    rw [h]

/-- Certificates identify the same arrow exactly when their expanded rule
trees agree. Agreement of the final judgment alone does not suffice. -/
theorem arrow_eq_iff (c d : Accepted T A) :
    c.arrow = d.arrow ↔ c.data.eval Tree.node = d.data.eval Tree.node := by
  rw [← action_eq_iff]
  exact ⟨congrArg Context.action, Context.action_injective _ _⟩

def unfolding (T : Presentation.{j, r}) [DecidableEq T.Judgment] (A : T.Judgment) :
    Setoid (Accepted T A) :=
  ⟨fun c d => c.data.eval Tree.node = d.data.eval Tree.node,
    ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩⟩

variable [DecidableEq T.Rule]

/-- A real call to the checked compiler represents the given morphism. -/
theorem compile_arrow (f : Context.empty T ⟶ Context.singleton A) :
    ∃ c : Accepted T A, compileChecked (closedTree (f.forest 0)) A = some c.data ∧ c.arrow = f := by
  obtain ⟨data, built, ev⟩ := compileChecked_closed (f.forest 0)
  let c : Accepted T A := ⟨data, compileChecked_accepts _ _ built⟩
  refine ⟨c, built, ?_⟩
  have same : c.proof = f.forest 0 :=
    closedTree_injective A (Option.some.inj (c.expands.symm.trans ev))
  unfold arrow
  rw [same]
  exact (Derivation.arrowEquiv _ _).apply_symm_apply f

def quotientEquiv (T : Presentation.{j, r}) [DecidableEq T.Judgment] [DecidableEq T.Rule]
    (A : T.Judgment) :
    Quotient (unfolding T A) ≃ (Context.empty T ⟶ Context.singleton A) :=
  Equiv.ofBijective (Quotient.lift arrow (fun c d h => (arrow_eq_iff c d).mpr h)) (by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ c =>
        induction y using Quotient.inductionOn with
        | _ d => exact fun h => Quotient.sound ((arrow_eq_iff c d).mp h)
    · intro f
      obtain ⟨c, _, eq⟩ := compile_arrow f
      exact ⟨Quotient.mk _ c, eq⟩)

/-- Recompile after cut. The second proof may use the supplied premise
many times or discard it. The resulting action is the composite in all
models, and the new data have passed the checker. -/
theorem compile_cut {B : T.Judgment} (c : Accepted T A)
    (g : Context.singleton (T := T) A ⟶ Context.singleton B) :
    ∃ d : Accepted T B,
      compileChecked (closedTree ((g.forest 0).substitute c.arrow.forest)) B = some d.data ∧
      d.action = c.action ≫ Context.action g := by
  obtain ⟨d, built, eq⟩ := compile_arrow (c.arrow ≫ g)
  refine ⟨d, ?_, ?_⟩
  · rw [Context.forest_comp] at built
    exact built
  · unfold action
    rw [eq]
    exact (Context.interpretations T).map_comp c.arrow g

end
end Accepted

namespace Repeated

/-- A leaf and a binary rule, all at one judgment. -/
def theory : Presentation where
  Judgment := Unit
  Rule := Bool
  arity r := if r then 2 else 0
  premise _ _ := ()
  conclusion _ := ()

local instance : DecidableEq theory.Judgment := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq theory.Rule := inferInstanceAs (DecidableEq Bool)

def shared : Accepted theory () :=
  ⟨⟨[⟨false, []⟩, ⟨true, [0, 0]⟩], 1⟩, rfl⟩

def separate : Accepted theory () :=
  ⟨⟨[⟨false, []⟩, ⟨false, []⟩, ⟨true, [0, 1]⟩], 2⟩, rfl⟩

theorem different_sizes :
    shared.arrow = separate.arrow ∧ shared.data.nodeCount = 2 ∧ separate.data.nodeCount = 3 ∧
    shared.data.expandedSize = some 3 :=
  ⟨(Accepted.arrow_eq_iff _ _).mpr rfl, rfl, rfl, rfl⟩

theorem producers :
    compile (T := theory) (.node true [.node false [], .node false []]) = some shared.data ∧
    compileUnshared (T := theory) (.node true [.node false [], .node false []]) =
      some separate.data := by
  have count (f g : theory.Rule) : (Tree.node f [.node g [], .node g []]).nodeCount = 3 := by
    simp [Tree.nodeCount]
  unfold compile compileUnshared
  erw [count true false]
  exact ⟨rfl, rfl⟩

end Repeated

end Foundation.Logic.SharedInference
