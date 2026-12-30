module

public import Foundation.Crypto.Logic.Polygraph.ResearchMixedGuards
public import Foundation.Crypto.Semantics.TimedExecution

/-!
# Compiling both sides of a mixed comparison

A frame records the inactive wires around the current instruction. The
backend has to support those wires and account for their handling. Tensor
runs the left branch before the right, threading the same physical state.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.MachineCompiler
open Foundation.Probability TimedExecution
open CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements
open WiringUnion MixedCompletion
variable {Box Req Budget State S Rule : Type} [DecidableEq Req]
variable {s : Signature Box Req Budget} {V : s.PortAtom → Type}
variable {valid : Req → Prop} {a b c d : Port s}

inductive Frame (s : Signature Box Req Budget) where
  | root
  | left (outer : Frame s) (fixed : Port s)
  | right (outer : Frame s) (fixed : Port s)

def Frame.shape : Frame s → Port s → Port s
  | .root, a => a
  | .left outer d, a => outer.shape (.pair a d)
  | .right outer d, a => outer.shape (.pair d a)

abbrev Data (V : s.PortAtom → Type) (State : Type) (a : Port s) := State × Bundle V a
abbrev Op (V : s.PortAtom → Type) (State : Type) (a b : Port s) :=
  Data (s := s) V State a → PMF (Data (s := s) V State b)

noncomputable def thenOp (p : Op V State a b) (q : Op V State b c) :
    Op V State a c := fun x => (p x).bind q

noncomputable def Frame.act : (f : Frame s) → {a b : Port s} →
    Op V State a b → Op V State (f.shape a) (f.shape b)
  | .root, _, _, p => p
  | .left f d, a, b, p =>
    f.act (a := .pair a d) (b := .pair b d) (fun x =>
      (p (x.1, x.2.1)).map fun y => (y.1, (y.2, x.2.2)))
  | .right f d, a, b, p =>
    f.act (a := .pair d a) (b := .pair d b) (fun x =>
      (p (x.1, x.2.2)).map fun y => (y.1, (x.2.1, y.2)))

omit [DecidableEq Req] in
theorem frame_seq (f : Frame s) (p : Op V State a b) (q : Op V State b c) :
    f.act (thenOp p q) = thenOp (f.act p) (f.act q) := by
  induction f generalizing a b c with
  | root => rfl
  | left f d ih | right f d ih =>
    erw [Frame.act, Frame.act, Frame.act, ← ih]
    congr 1
    funext x
    unfold thenOp
    erw [PMF.map_bind, PMF.bind_map]
    rfl

structure Machine (s : Signature Box Req Budget) (V : s.PortAtom → Type) (State S : Type) where
  tick : S → PMF S
  ready : Port s → S → Prop
  read : (a : Port s) → S → Data (s := s) V State a

structure Impl (M : Machine s V State S) {a b : Port s} (op : Op V State a b) (cap : Nat) where
  run : (x : S) → Block M.tick x
  limit : ∀ x, (run x).budget ≤ cap
  law : ∀ x, M.ready a x → (run x).outcome.map (fun r => M.read b r.1) = op (M.read a x)
  returns : ∀ x, M.ready a x → ∀ r ∈ (run x).outcome.support,
    M.ready b r.1 ∧ r.1 ∈ (TimedExecution.eval M.tick r.2 x).support

variable {M : Machine s V State S} {i j : Nat}

noncomputable def Impl.seq {p : Op V State a b} {q : Op V State b c}
    (P : Impl M p i) (Q : Impl M q j) : Impl M (thenOp p q) (i+j) where
  run x := (P.run x).compose Q.run j (fun _ _ => Q.limit _)
  limit x := Nat.add_le_add_right (P.limit x) j
  law := by
    intro x hx
    simp only [Block.compose, PMF.map_bind, thenOp, ← P.law x hx, PMF.bind_map]
    apply Foundation.Probability.bind_congr_of_support
    intro mid hm
    simp only [PMF.map_comp, Function.comp_def]
    exact Q.law _ (P.returns x hx mid hm).1
  returns := by
    intro x hx r hr
    simp only [Block.compose, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨mid, hm, out, ho, rfl⟩ := hr
    have h := P.returns x hx mid hm
    have k := Q.returns _ h.1 out ho
    refine ⟨k.1, ?_⟩
    rw [TimedExecution.eval_add, PMF.mem_support_bind_iff]
    exact ⟨_, h.2, k.2⟩

structure Prices (s : Signature Box Req Budget) where
  box : Frame s → Box → Nat
  wire : Frame s → ∀ {a b : Port s}, Wiring s a b → Nat

def time (k : Prices s) : {a b : Port s} → Circuit s a b → Frame s → Nat
  | _, _, .box i, f => k.box f i
  | _, _, .wire w, f => k.wire f w
  | _, _, .seq x y, f => time k x f + time k y f
  | _, _, .tensor (m := b) (n' := c) x y, f =>
    time k x (.left f c) + time k y (.right f b)

noncomputable def op (m : Model s valid V State) (p : Circuit s a b)
    (h : Holds valid p.needs) : Op V State a b :=
  fun x => evaluate m p h x.1 x.2

structure Backend (M : Machine s V State S) (m : Model s valid V State) (k : Prices s) where
  box : ∀ (i : Box) (f : Frame s) (h : Holds valid (s.needs i)),
    Impl M (f.act (op m (.box i) h)) (k.box f i)
  wire : ∀ {a b} (w : Wiring s a b) (f : Frame s) (h : Holds valid ∅),
    Impl M (f.act (op m (.wire w) h)) (k.wire f w)

variable {m : Model s valid V State} {k : Prices s}

noncomputable def compile (K : Backend M m k) : {a b : Port s} → (p : Circuit s a b) →
    (f : Frame s) → (h : Holds valid p.needs) → Impl M (f.act (op m p h)) (time k p f)
  | _, _, .box i, f, h => K.box i f h
  | _, _, .wire w, f, h => K.wire w f h
  | _, _, .seq x y, f, h => by
    let l := h.restrict Finset.subset_union_left
    let r := h.restrict Finset.subset_union_right
    change Impl M (f.act (thenOp (op m x l) (op m y r))) _
    rw [frame_seq]
    exact (compile K x f l).seq (compile K y f r)
  | _, _, .tensor (m := b) (n' := c) x y, f, h => by
    let l := h.restrict Finset.subset_union_left
    let r := h.restrict Finset.subset_union_right
    have tensor : op m (.tensor x y) h = thenOp
        ((Frame.left .root c).act (op m x l)) ((Frame.right .root b).act (op m y r)) := by
      funext input
      simp only [op, evaluate, thenOp, Frame.act]
      erw [PMF.bind_map]
      rfl
    erw [tensor, frame_seq]
    exact (compile K x (.left f c) l).seq (compile K y (.right f b) r)

variable {r : Rule → Relator s} {left right : Circuit s a b}

def ReturnsBy (M : Machine s V State S) (x : S) (b : Port s)
    (blk : Block M.tick x) (cap : Nat) : Prop :=
  ∀ y ∈ blk.outcome.support, y.2 ≤ cap ∧ M.ready b y.1 ∧
    y.1 ∈ (TimedExecution.eval M.tick y.2 x).support

omit [DecidableEq Req] in
theorem Impl.returnsBy {p : Op V State a b} (P : Impl M p i) (x : S) (h : M.ready a x) :
    ReturnsBy M x b (P.run x) i :=
  fun y hy => ⟨((P.run x).bounded y hy).trans (P.limit x), P.returns x h y hy⟩

variable [DecidableEq Box] [DecidableEq s.PortAtom]

structure Output (M : Machine s V State S) (k : Prices s) (valid : Req → Prop)
    (p q : Walk r left right) (x : S) where
  comparison : PresentedCell (FiniteInput.basis r) p q
  conditions : Holds valid (PresentedCell.support comparison)
  before : Block M.tick x
  after : Block M.tick x
  before_ok : ReturnsBy M x b before (time k left .root)
  after_ok : ReturnsBy M x b after (time k right .root)
  same : before.outcome.map (fun y => M.read b y.1) = after.outcome.map (fun y => M.read b y.1)

/-- The comparison is synthesized. Kernel equality uses soundness of one
boundary track, not an assumption that compilation preserves exact time. -/
noncomputable def compilePair (model : CheckedModel r valid V State) (K : Backend M model.base k)
    (p q : Walk r left right)
    (h : Holds valid (RewriteTrack.support p ∪ RewriteTrack.support q))
    (x : S) (hx : M.ready a x) : Output M k valid p q x := by
  let ok := h.restrict Finset.subset_union_left
  let hl := ok.restrict p.boundaries.1
  let hr := ok.restrict p.boundaries.2
  let P := compile K left .root hl
  let Q := compile K right .root hr
  refine ⟨FiniteInput.generate p q, by rw [FiniteInput.generate_support]; exact h,
    P.run x, Q.run x, P.returnsBy x hx, Q.returnsBy x hx, ?_⟩
  exact (P.law x hx).trans ((track_sound (checked model) p ok hl hr
    (M.read a x).1 (M.read a x).2).trans (Q.law x hx).symm)

end CryptoLogic.Polygraph.MixedCircuit.Stateful.MachineCompiler
