module

public import Foundation.CHK.PPT.Execution

/-!
# Realizing adaptive strategies

A local distribution must come from a closed computation. The simulation is structural at
requests, including continuations for every typed response. Replacing the oracle by a handler
then preserves the monitored law with a multiplicative worst-case time overhead.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability

variable {Q R X W : Type}

/-- Correspondence between a machine computation and a typed query tree. -/
inductive Implements (req : Q → Cell) (resp : R → Cell) (out : X → Cell) :
    Trace → Query Q R X → Nat → Prop where
  /-- Return the encoding of the typed result. -/
  | ret (x : X) (n : Nat) : Implements req resp out (.ret (out x)) (.done x) n
  /-- Pay one transition for internal work. -/
  | step {p t n} (h : Implements req resp out p t n) :
      Implements req resp out (.step p) t (n + 1)
  /-- Charge one request and cover every typed response. -/
  | ask (q : Q) {k f n} (h : ∀ r, Implements req resp out (k (resp r)) (f r) n) :
      Implements req resp out (.ask (req q) k) (.ask q f) (n + 1)
  /-- Account for both continuations of an unbiased bit. -/
  | flip {k f n} (h : ∀ b, Implements req resp out (k b) (f b) n) :
      Implements req resp out (.flip k) (.draw sampleBit f) (n + 1)
  /-- Implement a typed sample with a separately timed local program. -/
  | draw {Y : Type} (law : PMF Y) (e : Y → Cell) {p k f n m}
      (sample : Runs closed p n (law.map e))
      (h : ∀ y, Implements req resp out (k (e y)) (f y) m) :
      Implements req resp out (p.bind k) (.draw law f) (n + m)
  /-- Increase the allowance without changing the execution. -/
  | weaken {p t n m} (h : Implements req resp out p t n) (le : n ≤ m) :
      Implements req resp out p t m

/-- Encode an early witness or an ordinary result. -/
def tag (w : W → Cell) (e : X → Cell) : W ⊕ X → Cell
  | .inl x => .stop (w x)
  | .inr x => .reply (e x)

/-- Stop on a flagged request and reply normally otherwise. -/
def reaction (w : W → Cell) (resp : R → Cell) (answer : Q → R) (flag : Q → Option W)
    (q : Q) : Cell :=
  match flag q with
  | some x => .stop (w x)
  | none => .reply (resp (answer q))

variable {req : Q → Cell} {resp : R → Cell} {out : X → Cell}
    {p : Trace} {t : Query Q R X} {n : Nat}

theorem Implements.bounded (h : Implements req resp out p t n) : t.Bounded n := by
  induction h with
  | ret => trivial
  | step _ ih => exact ih.mono (Nat.le_succ _)
  | ask _ _ ih => exact ⟨Nat.succ_pos _, ih⟩
  | flip _ ih => exact fun b => (ih b).mono (Nat.le_succ _)
  | draw _ _ _ _ ih => exact fun y => (ih y).mono (Nat.le_add_left _ _)
  | weaken _ le ih => exact ih.mono le

theorem Implements.intercept (h : Implements req resp out p t n)
    (o : Oracle) (handler : Cell → Trace) (fee : Nat) (answer : Q → R)
    (flag : Q → Option W) (w : W → Cell)
    (service : ∀ q, Runs o (handler (req q)) fee
      (PMF.pure (reaction w resp answer flag q))) :
    Runs o (p.intercept handler) (n * (fee + 1))
      ((t.monitor answer flag).map (tag w out)) := by
  induction h with
  | ret x n =>
    rw [Query.monitor, PMF.pure_map]
    exact Runs.ret _ _ _
  | @step p t n _ ih =>
    rw [Nat.succ_mul]
    exact ih.step.mono (by omega)
  | @ask q k f n _ ih =>
    rw [Nat.succ_mul, Trace.intercept, Query.monitor]
    have hh := service q
    unfold reaction at hh
    cases he : flag q with
    | none =>
      rw [he] at hh
      exact (hh.thenDo (ih (answer q))).step.mono (by omega)
    | some a =>
      rw [he] at hh
      rw [PMF.pure_map]
      refine Runs.mono (Runs.step (Runs.thenDo hh (m := 0) ?_)) (by omega)
      exact Runs.ret o (.stop (w a)) 0
  | @flip k f n _ ih =>
    rw [Nat.succ_mul, Query.monitor, PMF.map_bind]
    exact ⟨⟨by omega, fun b => (ih b).time.mono (by omega)⟩,
      congrArg (PMF.bind sampleBit) (funext fun b => (ih b).result)⟩
  | @draw Y law e a k f l m sample _ ih =>
    rw [sample.time.closed_intercept, Query.monitor, PMF.map_bind, Nat.add_mul]
    exact ((sample.localize o).bind ih).mono
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos fee)) _)
  | weaken _ le ih => exact ih.mono (Nat.mul_le_mul_right _ le)

end CHK.PPT
