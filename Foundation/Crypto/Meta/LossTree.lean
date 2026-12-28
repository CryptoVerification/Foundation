module

public import Foundation.Crypto.Core.Bound

/-!
# Loss expressions for proof trees

Substitution acts on every occurrence of every assumption.
-/

@[expose] public section

namespace CryptoLogic
open scoped ENNReal

/-- Quantitative loss retains the same branch structure as the derivation. -/
inductive LossTree (length : Nat) where
  /-- Read the bound at position `i` of the input context. -/
  | hypothesis (i : Fin length)
  /-- Transform the bound computed by one subtree. -/
  | unary (loss : AdvantageBound) (child : LossTree length)
  /-- Transform the two child bounds separately and add the results. -/
  | binary (left right : AdvantageBound) (l r : LossTree length)

namespace LossTree

/-- Evaluate the bound at security parameter `n` using the input advantage profiles `ε`. -/
def eval {length} (t : LossTree length) (ε : Fin length → Nat → ℝ≥0∞) (n : Nat) : ℝ≥0∞ :=
  match t with
  | .hypothesis i => ε i n
  | .unary loss t => loss.eval n (t.eval ε n)
  | .binary left right l r => left.eval n (l.eval ε n) + right.eval n (r.eval ε n)

/-- Replace each hypothesis variable by its loss tree in the new context. -/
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
