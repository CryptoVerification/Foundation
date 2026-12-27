import Foundation.Crypto.Core.Bound

/-! Substitution acts on every occurrence of every assumption. -/

namespace CryptoLogic
open scoped ENNReal

/-- Quantitative loss retains the same branch structure as the derivation. -/
inductive LossTree (length : Nat) where
  | hypothesis (i : Fin length)
  | unary (loss : AdvantageBound) (child : LossTree length)
  | binary (left right : AdvantageBound) (l r : LossTree length)

namespace LossTree

def eval {length} (t : LossTree length) (ε : Fin length → Nat → ℝ≥0∞) (n : Nat) : ℝ≥0∞ :=
  match t with
  | .hypothesis i => ε i n
  | .unary loss t => loss.eval n (t.eval ε n)
  | .binary left right l r => left.eval n (l.eval ε n) + right.eval n (r.eval ε n)

def substitute {length targetLength} (t : LossTree length)
    (f : Fin length → LossTree targetLength) : LossTree targetLength :=
  match t with
  | .hypothesis i => f i
  | .unary loss t => .unary loss (t.substitute f)
  | .binary left right l r => .binary left right (l.substitute f) (r.substitute f)

theorem eval_substitute {length targetLength} (t : LossTree length)
    (f : Fin length → LossTree targetLength) (ε) (n) :
    (t.substitute f).eval ε n = t.eval (fun i m => (f i).eval ε m) n := by
  induction t with
  | hypothesis i => rfl
  | unary loss t ih => simp [substitute, eval, ih]
  | binary left right l r hl hr => simp [substitute, eval, hl, hr]

end LossTree

end CryptoLogic
