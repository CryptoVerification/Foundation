module

public import Foundation.Oracle.Composition
public import Foundation.Oracle.ResultMap
public import Foundation.Probability.Category

/-!
# The category of adaptive programs graded by queries

Adaptive programs form a category with worst-case query grades.
An oracle interprets a map as a stochastic transformation of the result,
private state and accumulated transcript. Inlining changes the interface,
so only the state and result can be compared across that translation.
-/

@[expose] public section

namespace CryptoOracle

open CategoryTheory Foundation.Probability

universe u v w x y z s

namespace Program

variable {Q : Type u} {A : Type v} {X : Type w} {Y : Type x} {Z : Type y}

theorem bind_done (p : Program Q A X) : p.bind Program.done = p := by
  induction p with
  | done => rfl
  | query q _ ih => exact congrArg (query q) (funext ih)
  | coin _ ih => exact congrArg coin (funext ih)

theorem bind_assoc (p : Program Q A X) (f : X → Program Q A Y) (g : Y → Program Q A Z) :
    (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | done => rfl
  | query q _ ih => exact congrArg (query q) (funext ih)
  | coin _ ih => exact congrArg coin (funext ih)

theorem mapResult_eq_bind (f : X → Y) (p : Program Q A X) :
    p.mapResult f = p.bind (fun a => .done (f a)) := by
  induction p with
  | done => rfl
  | query q _ ih => exact congrArg (query q) (funext ih)
  | coin _ ih => exact congrArg coin (funext ih)

variable {Q' : Type y} {A' : Type z} (h : Q → Program Q' A' A)

theorem inline_bind (p : Program Q A X) (f : X → Program Q A Y) :
    inline h (p.bind f) = (inline h p).bind (fun a => inline h (f a)) := by
  induction p with
  | done => rfl
  | query q _ ih =>
    simp only [bind, inline, bind_assoc]
    exact congrArg (h q).bind (funext ih)
  | coin _ ih => exact congrArg coin (funext ih)

theorem BoundedQueries.inline {p : Program Q A X} {q r : Nat}
    (hp : p.BoundedQueries q) (hh : ∀ req, (h req).BoundedQueries r) :
    (Program.inline h p).BoundedQueries (q * r) := by
  induction hp with
  | done => exact .done _ _
  | query request next q _ ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (hh request).bind _ ih
  | coin _ _ _ ih => exact .coin _ _ ih

end Program

/-- Objects are result types. Request and response types index the category. -/
structure Interface (Q : Type u) (A : Type v) where
  carrier : Type w

namespace Interface

variable {Q : Type u} {A : Type v} {Q' : Type x} {A' : Type y}
  {State : Type s} {X Y Z : Interface.{u, v, w} Q A}

instance category : Category (Interface.{u, v, w} Q A) where
  Hom X Y := X.carrier → Program Q A Y.carrier
  id _ := Program.done
  comp f g := fun x => (f x).bind g
  id_comp _ := rfl
  comp_id f := funext fun x => (f x).bind_done
  assoc f g h := funext fun x => (f x).bind_assoc g h

def Within (f : X ⟶ Y) (q : Nat) : Prop := ∀ x, (f x).BoundedQueries q

theorem within_id (X : Interface.{u, v, w} Q A) : Within (𝟙 X) 0 := fun _ => .done _ _

theorem Within.mono {f : X ⟶ Y} {q r} (hf : Within f q) (le : q ≤ r) :
    Within f r := fun x => (hf x).mono le

theorem Within.comp {f : X ⟶ Y} {g : Y ⟶ Z} {q r} (hf : Within f q) (hg : Within g r) :
    Within (f ≫ g) (q + r) := fun x => (hf x).bind g hg

/-- Execution from any previous transcript, with the actual final private
state passed to the next program. -/
noncomputable def execute (oracle : Oracle Q A State) (f : X ⟶ Y) :
    Kernel (Outcome Q A X.carrier State) (Outcome Q A Y.carrier State) :=
  fun input => ((f input.result).run oracle input.state).map fun output =>
    {output with trace := input.trace ++ output.trace}

theorem execute_id (oracle : Oracle Q A State) (X : Interface.{u, v, w} Q A) :
    execute oracle (𝟙 X) = Kernel.det id := by
  funext x
  change (PMF.pure (⟨x.result, x.state, []⟩ : Outcome Q A X.carrier State)).map _ = _
  rw [PMF.pure_map, List.append_nil]
  rfl

theorem execute_comp (oracle : Oracle Q A State) (f : X ⟶ Y) (g : Y ⟶ Z) :
    execute oracle (f ≫ g) = Kernel.seq (execute oracle f) (execute oracle g) := by
  funext input
  change (((f input.result).bind g).run oracle input.state).map _ = _
  simp only [Program.run_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, Kernel.seq,
    execute, PMF.bind_map, List.append_assoc]

noncomputable def semantics (oracle : Oracle Q A State) :
    Interface.{u, v, w} Q A ⥤ Stoch.{max u v w s} where
  obj X := Stoch.of (Outcome Q A X.carrier State)
  map := execute oracle
  map_id := execute_id oracle
  map_comp := execute_comp oracle

theorem Within.trace {f : X ⟶ Y} {q} (hf : Within f q) (oracle : Oracle Q A State)
    (input : Outcome Q A X.carrier State) (out)
    (reachable : out ∈ (execute oracle f input).support) :
    out.trace.length ≤ input.trace.length + q := by
  obtain ⟨result, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reachable
  exact (List.length_append ..).le.trans
    (Nat.add_le_add_left ((hf input.result).trace_length_le oracle input.state result hr) _)

/-- A handler expands a high-level query to typed lower-level syntax. -/
def expand (h : Q → Program Q' A' A) :
    Interface.{u, v, w} Q A ⥤ Interface.{x, y, w} Q' A' where
  obj X := ⟨X.carrier⟩
  map f := fun x => Program.inline h (f x)
  map_id _ := rfl
  map_comp f g := funext fun x => Program.inline_bind h (f x) g

theorem Within.expand {f : X ⟶ Y} {q r} (hf : Within f q) (h : Q → Program Q' A' A)
    (hh : ∀ req, (h req).BoundedQueries r) :
    Within ((Interface.expand h).map f) (q * r) :=
  fun x => Program.BoundedQueries.inline h (hf x) hh

/-- Forgetting the trace commutes with inlining on the joint state-result
law. Different interfaces can have different query traces. -/
theorem expand_result (h : Q → Program Q' A' A) (oracle : Oracle Q' A' State)
    (f : X ⟶ Y) (x : X.carrier) (s : State) :
    (((expand h).map f x).run oracle s).map Program.resultState =
      ((f x).run (Program.implementedOracle h oracle) s).map Program.resultState :=
  Program.inline_run h _ oracle s

end Interface
end CryptoOracle

namespace CryptoOracle.Program

open CategoryTheory Foundation.Probability

universe u v w s
variable {Q : Type u} {A : Type v} {X : Type w} {State : Type s}

/-- A closed oracle computation is an arrow with no external input. -/
def arrow (p : Program Q A X) :
    (⟨PUnit⟩ : Interface.{u, v, w} Q A) ⟶ (⟨X⟩ : Interface.{u, v, w} Q A) := fun _ => p

theorem arrow_within (p : Program Q A X) (q : Nat) :
    Interface.Within p.arrow q ↔ p.BoundedQueries q :=
  ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-- Start with the given private state and the empty public transcript. -/
theorem arrow_run (p : Program Q A X) (oracle : Oracle Q A State) (s : State) :
    (Interface.semantics oracle).map p.arrow ⟨PUnit.unit, s, []⟩ = p.run oracle s :=
  PMF.map_id _

theorem arrow_event (p : Program Q A X) (oracle : Oracle Q A State) (s : State)
    (event : X → Prop) :
    eventProb ((p.run oracle s).map Outcome.result) event =
      Kernel.test ((Interface.semantics oracle).map p.arrow)
        (fun out => event out.result) ⟨PUnit.unit, s, []⟩ := by
  unfold Kernel.test
  rw [arrow_run]
  exact congrFun (Kernel.test_det (Kernel.state (p.run oracle s)) Outcome.result event) ()

end CryptoOracle.Program
