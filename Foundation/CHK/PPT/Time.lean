module

public import Foundation.CHK.PPT.Execution
public import Foundation.Crypto.Semantics.Asymptotic.PolynomiallyBounded

/-!
# Inferring a polynomial clock from code

The bound allows an arbitrary answer at every oracle call, even if the same question
is asked twice. A loop multiplies the body cost by the parameter. A local handler is
charged at every potential call, including calls before an early exit.
-/

@[expose] public section

namespace CHK.PPT.Trace

/-- Maximum depth even when replies depend on the entire execution history. -/
inductive Depth : Trace → Nat → Prop where
  /-- Returning an existing cell takes no transitions. -/
  | ret (x : Cell) (n : Nat) : Depth (.ret x) n
  /-- Count an internal instruction. -/
  | step {p n} (h : Depth p n) : Depth (.step p) (n + 1)
  /-- Both coin outcomes must fit the remaining budget. -/
  | flip {k n} (h : ∀ b, Depth (k b) n) : Depth (.flip k) (n + 1)
  /-- Allow any response from the environment. -/
  | ask (q : Cell) {k n} (h : ∀ x, Depth (k x) n) : Depth (.ask q k) (n + 1)
  /-- Increase a static allowance. -/
  | weaken {p m n} (h : Depth p m) (le : m ≤ n) : Depth p n

namespace Depth

variable {p : Trace} {k : Cell → Trace} {m n : Nat}

theorem bind (h : Depth p m) (hk : ∀ x, Depth (k x) n) : Depth (p.bind k) (m + n) := by
  induction h with
  | ret x _ => exact (hk x).weaken (by omega)
  | step _ ih => exact ih.step.weaken (by omega)
  | flip _ ih => exact (flip ih).weaken (by omega)
  | ask q _ ih => exact (ask q ih).weaken (by omega)
  | weaken _ le ih => exact ih.weaken (by omega)

theorem intercept (h : Depth p m) (hk : ∀ x, Depth (k x) n) :
    Depth (p.intercept k) (m * (n + 1)) := by
  induction h with
  | ret => exact .ret _ _
  | step _ ih => rw [Nat.succ_mul]; exact ih.step.weaken (by omega)
  | flip _ ih => rw [Nat.succ_mul]; exact (flip ih).weaken (by omega)
  | @ask q f t _ ih =>
    rw [Nat.succ_mul, Trace.intercept]
    refine (step (bind (n := t * (n + 1)) (hk q) ?_)).weaken (by omega)
    intro a
    split
    · exact ih _
    · exact .ret _ _
  | weaken _ le ih => exact ih.weaken (Nat.mul_le_mul_right _ le)

theorem iter (hk : ∀ x, Depth (k x) n) (t : Nat) (x : Cell) :
    Depth (Trace.iter k t x) (t * (n + 1)) := by
  induction t generalizing x with
  | zero => exact .ret _ _
  | succ t ih =>
    rw [Nat.succ_mul]
    exact ((hk x).bind ih).step.weaken (by omega)

end Depth
end CHK.PPT.Trace

namespace CHK.PPT.Code

open Trace

/-- A syntax-directed upper bound independent of the input and oracle. -/
def time : Code → Nat → Nat
  | .input | .nil | .coin | .ask => fun _ => 1
  | .fst p | .snd p => fun n => p.time n + 1
  | .pair p q | .seq p q => fun n => p.time n + q.time n + 1
  | .branch t p q => fun n => t.time n + (p.time n + q.time n) + 1
  | .loop p => fun n => n * (p.time n + 1) + 1
  | .catchCalls p h => fun n => p.time n * (h.time n + 1) + 1

theorem polynomial (p : Code) : PolynomiallyBounded p.time := by
  induction p with
  | input | nil | coin | ask => exact .const 1
  | fst _ ih | snd _ ih => exact ih.add (.const 1)
  | pair _ _ a b | seq _ _ a b => exact (a.add b).add (.const 1)
  | branch _ _ _ a b c => exact (a.add (b.add c)).add (.const 1)
  | loop _ ih => exact (PolynomiallyBounded.id.mul (ih.add (.const 1))).add (.const 1)
  | catchCalls _ _ a b => exact (a.mul (b.add (.const 1))).add (.const 1)

theorem depth (p : Code) (n : Nat) (x : Cell) : Depth (p.run n x) (p.time n) := by
  induction p generalizing x with
  | input | nil => exact .step (.ret _ _)
  | coin => exact .flip fun _ => .ret _ _
  | ask => exact .ask _ fun _ => .ret _ _
  | fst _ ih | snd _ ih => exact .step ((ih x).bind (n := 0) fun _ => .ret _ _)
  | pair _ _ a b =>
    exact .step ((a x).bind fun _ => (b x).bind (n := 0) fun _ => .ret _ _)
  | seq _ _ a b => exact .step ((a x).bind b)
  | branch _ p q a b c =>
    refine .step ((a x).bind (n := p.time n + q.time n) ?_)
    intro v
    split
    · exact (b x).weaken (Nat.le_add_right _ _)
    · exact (c x).weaken (Nat.le_add_left _ _)
  | loop _ ih => exact .step (Depth.iter ih n x)
  | catchCalls _ _ a b => exact .step ((a x).intercept fun _ => b _)

end CHK.PPT.Code
