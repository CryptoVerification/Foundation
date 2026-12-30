module

public import Foundation.SQIsign.Reduction.Execution

/-!
# Compile an instruction clock to a finite iteration program

The transformed program never receives a parameter-dependent unrolling.
Products become nested loops or composition of the two iterators.
-/

@[expose] public section

namespace SQIsign.Reduction

open CHK.PPT Foundation.Probability
open scoped ENNReal
noncomputable section

variable {X : Type}

/-- Iterate the same stochastic transition with fresh independent draws. -/
def walk (f : X → PMF X) : Nat → X → PMF X
  | 0, x => PMF.pure x
  | k + 1, x => (f x).bind (walk f k)

theorem walk_add (f : X → PMF X) (j k : Nat) (x : X) :
    walk f (j + k) x = (walk f j x).bind (walk f k) := by
  induction j generalizing x with
  | zero => simp [walk]
  | succ j ih => simp only [Nat.succ_add, walk, funext ih, PMF.bind_bind]

theorem walk_mul (f : X → PMF X) (j k : Nat) (x : X) :
    walk f (j * k) x = walk (walk f k) j x := by
  induction j generalizing x with
  | zero => simp [walk]
  | succ j ih => rw [Nat.succ_mul, Nat.add_comm, walk_add, walk]; rw [funext ih]

private theorem walk_close {f g : X → PMF X} {ε : ℝ≥0∞}
    (ok : ∀ x, Close (f x) (g x) ε) (j : Nat) (x : X) :
    Close (walk f j x) (walk g j x) (j * ε) := by
  induction j generalizing x with
  | zero => simpa [walk] using ObserverBound.of_eq (fun _ => True) (left := PMF.pure x) rfl
  | succ j ih =>
    rw [walk, walk, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact bind_close (ok x) ih

/-- Run the body once for each unit of the unary parameter. -/
theorem loop {n : Nat} {p : Code} {e : X → Cell} {f : X → PMF X} {ε : ℝ≥0∞}
    (ok : ∀ x, Run n p (e x) e (f x) ε) (x : X) :
    Run n (.loop p) (e x) e (walk f n x) (n * ε) := by
  unfold Run at ok
  choose g hg using ok
  have aux (i : Nat) (y : X) : Runs closed (Trace.iter (fun a => p.run n a) i (e y))
      (i * (p.time n + 1)) ((walk g i y).map e) := by
    induction i generalizing y with
    | zero => simp only [Trace.iter, walk, PMF.pure_map]; exact Runs.ret _ _ _
    | succ j ih =>
      rw [Trace.iter, walk, PMF.map_bind,
        show (j + 1) * (p.time n + 1) = p.time n + j * (p.time n + 1) + 1 by
          rw [Nat.succ_mul]; omega]
      exact Runs.step ((hg y).1.bind ih)
  exact ⟨walk g n x, (aux n x).step, walk_close (fun y => (hg y).2) n x⟩

end

/-- Compile exactly the static number of steps charged for a source program. -/
def clock : Code → Code → Code
  | .input, f | .nil, f | .ask, f | .coin, f => f
  | .fst p, f | .snd p, f => .seq f (clock p f)
  | .pair p q, f | .seq p q, f => .seq f (.seq (clock p f) (clock q f))
  | .branch t p q, f => .seq f (.seq (clock t f) (.seq (clock p f) (clock q f)))
  | .loop p, f => .seq f (.loop (.seq f (clock p f)))
  | .catchCalls p h, f => .seq f (clock p (.seq f (clock h f)))

noncomputable section
variable {X : Type} {n : Nat} {e : X → Cell} {f : X → PMF X} {ε : ℝ≥0∞}

/-- One call to the compiler gives a clock-independent finite program. -/
theorem clock_run (p body : Code)
    (ok : ∀ x, Run n body (e x) e (f x) ε) (x : X) :
    Run n (clock p body) (e x) e (walk f (p.time n) x) (p.time n * ε) := by
  have add {f : X → PMF X} {ε : ℝ≥0∞} {j k : Nat} {a b : Code}
      (u : ∀ y, Run n a (e y) e (walk f j y) (j * ε))
      (v : ∀ y, Run n b (e y) e (walk f k y) (k * ε)) (y : X) :
      Run n (.seq a b) (e y) e (walk f (j + k) y) (((j + k : Nat) : ℝ≥0∞) * ε) := by
    rw [walk_add, Nat.cast_add, add_mul]
    exact (u y).seq v
  have next {g : X → PMF X} {δ : ℝ≥0∞} {a b : Code} {j : Nat}
      (h : ∀ y, Run n a (e y) e (g y) δ)
      (k : ∀ y, Run n b (e y) e (walk g j y) (j * δ)) (y : X) :
      Run n (.seq a b) (e y) e (walk g (j + 1) y) (((j + 1 : Nat) : ℝ≥0∞) * δ) := by
    rw [walk, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (h y).seq k
  induction p generalizing body f ε x with
  | input | nil | ask | coin => simpa [clock, Code.time, walk] using ok x
  | fst p ih | snd p ih => exact next ok (ih _ ok) x
  | pair p q a b | seq p q a b =>
    exact next ok (add (a _ ok) (b _ ok)) x
  | branch t p q a b c =>
    exact next ok (add (a _ ok) (add (b _ ok) (c _ ok))) x
  | loop p ih =>
    rw [clock, Code.time]
    apply next ok
    intro y
    rw [walk_mul, Nat.cast_mul, mul_assoc]
    exact loop (next ok (ih _ ok)) y
  | catchCalls p h a b =>
    rw [clock, Code.time]
    apply next ok
    intro y
    rw [walk_mul, Nat.cast_mul, mul_assoc]
    exact a _ (next ok (b _ ok)) y

end
end SQIsign.Reduction
