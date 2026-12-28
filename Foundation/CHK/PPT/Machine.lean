module

public import Foundation.Machine.DeriveEncodable
public import Foundation.Probability.Query.Monitor

import all Mathlib.Tactic.DeriveEncodable

/-!
# A uniform probabilistic oracle machine

Registers hold immutable binary cells. Pair construction shares its inputs. A projection,
a tag test, a fair coin and an oracle exchange are elementary operations. Traversal, including
equality testing, must be programmed. A counted loop repeats its body once per unary security
parameter cell. Only the finite instruction tree is code. The interaction tree below is its
operational unfolding on one input.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability

/-- A value on the immutable pair machine. -/
inductive Cell where
  /-- Empty register. -/
  | nil
  /-- Two shared references to existing values. -/
  | pair (left right : Cell)
  deriving DecidableEq, Repr

namespace Cell

/-- Read the left child, returning empty on an empty register. -/
def fst : Cell → Cell
  | .nil => .nil
  | .pair x _ => x

/-- Read the right child, returning empty on an empty register. -/
def snd : Cell → Cell
  | .nil => .nil
  | .pair _ y => y

/-- Represent false by an empty register and true by a pair of empty registers. -/
def bit : Bool → Cell
  | false => .nil
  | true => .pair .nil .nil

/-- Distinguish a pair from an empty register. -/
def test : Cell → Bool
  | .nil => false
  | .pair _ _ => true

/-- Tag an interrupt carrying a witness. -/
def stop (x : Cell) := pair (bit false) x
/-- Tag a normal response or result. -/
def reply (x : Cell) := pair (bit true) x

end Cell

/-- Operational unfolding. Each nonterminal node costs one transition. -/
inductive Trace where
  /-- Finish with the given value. -/
  | ret (x : Cell)
  /-- Charge one internal transition. -/
  | step (p : Trace)
  /-- Sample a fair bit and continue on its value. -/
  | flip (k : Bool → Trace)
  /-- Exchange a request for a response with the current oracle. -/
  | ask (q : Cell) (k : Cell → Trace)

namespace Trace

/-- Continue from each return of a trace. -/
def bind (p : Trace) (k : Cell → Trace) : Trace :=
  match p with
  | .ret x => k x
  | .step t => .step (t.bind k)
  | .flip f => .flip fun b => (f b).bind k
  | .ask q f => .ask q fun a => (f a).bind k

/-- Install a local handler. A stop bypasses the entire suspended continuation. -/
def intercept (p : Trace) (h : Cell → Trace) : Trace :=
  match p with
  | .ret x => .ret (.reply x)
  | .step t => .step (t.intercept h)
  | .flip f => .flip fun b => (f b).intercept h
  | .ask q f => .step ((h q).bind fun a =>
    if a.fst.test then (f a.snd).intercept h else .ret (.stop a.snd))

/-- Unroll a counted loop, charging one transition per iteration before the body. -/
def iter (f : Cell → Trace) : Nat → Cell → Trace
  | 0, x => .ret x
  | k + 1, x => .step ((f x).bind (iter f k))

end Trace

/-- Finite instructions. No constants of a cryptographic type, laws or host continuations. -/
inductive Code where
  /-- Copy the input reference. -/
  | input
  /-- Clear the register. -/
  | nil
  /-- Draw one independent unbiased bit. -/
  | coin
  /-- Send the current input to the nearest enclosing handler or external oracle. -/
  | ask
  /-- Project the left child of a result. -/
  | fst (p : Code)
  /-- Project the right child of a result. -/
  | snd (p : Code)
  /-- Evaluate both programs in order on the same input and pair their results. -/
  | pair (p q : Code)
  /-- Pass the first result to the second program. -/
  | seq (p q : Code)
  /-- Choose the first branch for a nonempty test result. -/
  | branch (test yes no : Code)
  /-- Repeat the body once per unit of the security parameter. -/
  | loop (body : Code)
  /-- Handle requests locally with access to the saved input and request. -/
  | catchCalls (body handler : Code)
  deriving Repr, DecidableEq

open scoped Machine.Encoding in
derive_encodable Code

namespace Code

/-- Execute at parameter n. A handler sees only the retained input and current request. -/
def run (n : Nat) (x : Cell) : Code → Trace
  | .input => .step (.ret x)
  | .nil => .step (.ret .nil)
  | .coin => .flip fun b => .ret (.bit b)
  | .ask => .ask x .ret
  | .fst p => .step ((p.run n x).bind fun a => .ret a.fst)
  | .snd p => .step ((p.run n x).bind fun a => .ret a.snd)
  | .pair p q => .step ((p.run n x).bind fun a =>
      (q.run n x).bind fun b => .ret (.pair a b))
  | .seq p q => .step ((p.run n x).bind fun a => q.run n a)
  | .branch t p q => .step ((t.run n x).bind fun a =>
      if a.test then p.run n x else q.run n x)
  | .loop p => .step (Trace.iter (fun a => p.run n a) n x)
  | .catchCalls p h => .step ((p.run n x).intercept fun q => h.run n (.pair x q))

end Code
end CHK.PPT
