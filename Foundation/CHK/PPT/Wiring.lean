module

public import Foundation.CHK.PPT.Execution

/-!
# Certified data movement

A wiring expression expands to ordinary instructions. Its size bounds all projections,
pair allocations and tag constants. Sequencing keeps the current input when needed.
-/

@[expose] public section

namespace CHK.PPT

/-- A finite layout of registers to pass to the next program. -/
inductive Wire where
  /-- Read the whole input. -/
  | root
  /-- Use an empty register. -/
  | zero
  /-- Select the left component. -/
  | l (a : Wire)
  /-- Select the right component. -/
  | r (a : Wire)
  /-- Group two register selections. -/
  | pair (a b : Wire)

namespace Wire

/-- Expand a register selection into machine instructions. -/
def code : Wire → Code
  | .root => .input
  | .zero => .nil
  | .l a => .fst a.code
  | .r a => .snd a.code
  | .pair a b => .pair a.code b.code

/-- Evaluate a selection on an input cell. -/
def read (x : Cell) : Wire → Cell
  | .root => x
  | .zero => .nil
  | .l a => (a.read x).fst
  | .r a => (a.read x).snd
  | .pair a b => .pair (a.read x) (b.read x)

/-- Count transitions used by the expanded selection. -/
def cost : Wire → Nat
  | .root | .zero => 1
  | .l a | .r a => a.cost + 1
  | .pair a b => a.cost + (b.cost + 0) + 1

/-- Construct a tagged interrupt. -/
def stop (a : Wire) := pair zero a
/-- Construct a tagged reply. -/
def reply (a : Wire) := pair (pair zero zero) a

theorem runs (a : Wire) (o : Oracle) (n : Nat) (x : Cell) :
    Runs o (a.code.run n x) a.cost (PMF.pure (a.read x)) := by
  induction a with
  | root | zero => exact (Runs.ret _ _ 0).step
  | l a ih =>
    rw [code, Code.run]
    refine Runs.step (Runs.thenDo (m := 0) ih ?_)
    exact Runs.ret _ _ 0
  | r a ih =>
    rw [code, Code.run]
    refine Runs.step (Runs.thenDo (m := 0) ih ?_)
    exact Runs.ret _ _ 0
  | pair a b ha hb =>
    rw [code, Code.run]
    refine Runs.step (Runs.thenDo ha (Runs.thenDo (m := 0) hb ?_))
    exact Runs.ret _ _ 0

end Wire

namespace Code

/-- Evaluate a subprogram and retain its original input to the left of its result. -/
def keep (p q : Code) := seq (pair input p) q

/-- Route a frame into a subprogram. -/
def feed (w : Wire) (p : Code) := seq w.code p

end Code

variable {o : Oracle} {x : Cell} {n a b t : Nat} {p q : Code} {μ : PMF Cell}

theorem Runs.wire {w : Wire} (le : w.cost ≤ t) :
    Runs o (w.code.run n x) t (PMF.pure (w.read x)) :=
  (w.runs o n x).mono le

theorem Runs.feed {w : Wire} (h : Runs o (p.run n (w.read x)) a μ)
    (le : w.cost + a + 1 ≤ t) : Runs o ((Code.feed w p).run n x) t μ := by
  rw [Code.feed, Code.run]
  refine Runs.mono (Runs.step (Runs.thenDo (w.runs o n x) ?_)) le
  exact h

theorem Runs.keep {Y : Type} {d : PMF Y} {e : Y → Cell} {f : Y → PMF Cell}
    (h : Runs o (p.run n x) a (d.map e))
    (k : ∀ y, Runs o (q.run n (.pair x (e y))) b (f y))
    (le : a + b + 3 ≤ t) :
    Runs o ((p.keep q).run n x) t (d.bind f) := by
  rw [Code.keep, Code.run, Code.run]
  have h' : Runs o ((p.run n x).bind fun y => .ret (.pair x y)) (a + 0)
      (d.map fun y => Cell.pair x (e y)) :=
    Runs.bind (f := fun y => PMF.pure (Cell.pair x (e y))) h fun _ => Runs.ret _ _ 0
  have pre := (Runs.thenDo (k := fun i => (p.run n x).bind fun y => .ret (.pair i y))
    (Runs.ret o x 0).step h').step
  exact (pre.bind k).step.mono (by omega)

theorem Runs.keepOne {v : Cell} (h : Runs o (p.run n x) a (PMF.pure v))
    (k : Runs o (q.run n (.pair x v)) b μ) (le : a + b + 3 ≤ t) :
    Runs o ((p.keep q).run n x) t μ := by
  rw [Code.keep, Code.run, Code.run]
  refine Runs.mono (Runs.step (Runs.thenDo (x := .pair x v) (m := b) (Runs.step
    (Runs.thenDo (Runs.ret o x 0).step (Runs.thenDo (m := 0) h ?_))) ?_)) (by omega)
  · exact Runs.ret o (.pair x v) 0
  · exact k

theorem Runs.branch {yes no : Code} {v : Cell} (h : Runs o (p.run n x) a (PMF.pure v))
    (k : Runs o ((if v.test then yes else no).run n x) b μ)
    (le : a + b + 1 ≤ t) : Runs o ((Code.branch p yes no).run n x) t μ := by
  rw [Code.run]
  refine Runs.mono (Runs.step (Runs.thenDo h ?_)) le
  split <;> simp_all

end CHK.PPT
