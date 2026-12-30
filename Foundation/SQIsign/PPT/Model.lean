module

public import Foundation.SQIsign.Security

/-!
# Concrete uniform machine classes for the two reductions

An implementation must run a single finite instruction tree with no oracle
calls escaping to the environment. A negligible simulation error allows
fixed-clock fair-bit samplers for non-dyadic finite distributions.
-/

@[expose] public section

namespace SQIsign.PPT

open CHK.PPT FiatShamir
open scoped ENNReal
noncomputable section

variable {X Y : Nat → Type}

/-- One code across parameters, with a uniform error bound on the input domain.
The fixed input and output encodings are supplied before quantifying over code. -/
def Implements (input : ∀ n, X n ↪ Cell) (output : ∀ n, Y n ↪ Cell)
    (domain : ∀ n, X n → Prop) (f : ∀ n, X n → PMF (Y n)) : Prop :=
  ∃ (code : Code) (ε : Nat → ℝ≥0∞), Negligible ε ∧
    ∀ n x, domain n x →
      let t := code.run n (input n x)
      t.Within CHK.PPT.closed (code.time n) ∧
        Close (t.law CHK.PPT.closed) ((f n x).map (output n)) (ε n)

/-- An exact execution certificate discharges both the clock and error obligations. -/
theorem exact_runs (input : ∀ n, X n ↪ Cell) (output : ∀ n, Y n ↪ Cell)
    (domain : ∀ n, X n → Prop) (f : ∀ n, X n → PMF (Y n)) (code : Code)
    (h : ∀ n x, domain n x → Runs CHK.PPT.closed (code.run n (input n x)) (code.time n)
      ((f n x).map (output n))) : Implements input output domain f := by
  refine ⟨code, fun _ => 0, Negligible.zero, ?_⟩
  intro n x hx
  exact ⟨(h n x hx).time, Foundation.Probability.ObserverBound.of_eq _ (h n x hx).result⟩

variable {S : Nat → Suite} {G : ∀ n, Geometry (S n)}

/-- Encodings shared by all tests and solvers. -/
structure Interface (G : ∀ n, Geometry (S n)) where
  /-- A public transcript batch. -/
  view : ∀ n, (S n).protocol.View ↪ Cell
  /-- A key with its external hints. -/
  hints : ∀ n, ((S n).Key × List (G n).Hint) ↪ Cell
  /-- A represented witness or failure. -/
  witness : ∀ n, Option (G n).Map ↪ Cell

/-- Booleans use the machine's fixed tag representation. -/
def bit : Bool ↪ Cell :=
  ⟨Cell.bit, by intro a b h; cases a <;> cases b <;> simp_all [Cell.bit]⟩

/-- Machine observers must work on every batch of the given length. -/
def tests (I : Interface G) (q : Nat → Nat) (D : Observer (protocols S)) : Prop :=
  Implements I.view (fun _ => bit) (fun n x => x.2.length = q n) D

/-- Solvers get only a public key and q external hints as input. -/
def solvers (I : Interface G) (q : Nat → Nat)
    (B : Solvers (protocols S) (fun n => (G n).Hint) (fun n => (G n).Map)) : Prop :=
  Implements I.hints I.witness (fun n x => x.2.length = q n) (fun n x => B n x.1 x.2)

end
end SQIsign.PPT
