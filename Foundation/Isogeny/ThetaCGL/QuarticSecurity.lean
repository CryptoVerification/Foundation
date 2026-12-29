module

public import Foundation.Isogeny.ThetaCGL.Quartic
public import Foundation.Isogeny.ThetaCGL.Security

/-!
# Collision resistance for the degree-four version

Compile n input blocks to exactly 2n binary choices. The probability
statement uses the same rooted graph problem as the degree-two version.
-/

@[expose] public section

namespace ThetaCGL.Quartic

open Foundation.Probability
open scoped ENNReal

/-- Consecutive pairs of bits, starting at the low end. -/
def blocks {n : Nat} (m : BitVec (2 * n)) : List Block :=
  List.ofFn fun j : Fin n => (m.getLsbD (2 * j), m.getLsbD (2 * j + 1))

theorem blocks_injective {n : Nat} : Function.Injective (@blocks n) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have e := congrFun (List.ofFn_injective h) ⟨k / 2, by omega⟩
  by_cases even : k = 2 * (k / 2)
  · conv => lhs; rw [even]
    conv => rhs; rw [even]
    exact congrArg Prod.fst e
  · have odd : k = 2 * (k / 2) + 1 := by omega
    conv => lhs; rw [odd]
    conv => rhs; rw [odd]
    exact congrArg Prod.snd e

variable {F : Type} [Field F] (root : F → F) (i : F) (t : Point F) (n : Nat)

/-- Collision in the genuine fourth-root evaluator. No binary translation
occurs in this game. -/
def Collision (z : BitVec (2 * n) × BitVec (2 * n)) : Prop :=
  z.1 ≠ z.2 ∧ hash root i t (blocks z.1) = hash root i t (blocks z.2)

variable [DecidableEq F]

/-- Only the graph reduction needs to track projective scaling. -/
def paths (z : BitVec (2 * n) × BitVec (2 * n)) : List F × List F :=
  (kernels (square root) t 1 (translate root i t 1 (blocks z.1)),
    kernels (square root) t 1 (translate root i t 1 (blocks z.2)))

variable [Fintype F] {root i t} (Q : Parameters root i) (ok : State t 1)

/-- Interpret the actual block encoding as an injective binary format. -/
def format (Q : Parameters root i) (ok : State t 1) (n : Nat) :
    CGL.Format F (BitVec (2 * n)) F where
  encode := ⟨fun m => translate root i t 1 (blocks m),
    (Q.injective ok one_ne_zero).comp blocks_injective⟩
  output := Function.Embedding.refl F
  low := 2 * n
  high := 2 * n
  length := by intro m; simp [length, blocks]

include Q ok

theorem equivalent (z : BitVec (2 * n) × BitVec (2 * n)) :
    Collision root i t n z ↔ ThetaCGL.Collision (format Q ok n) (square root) t z := by
  have e (m : BitVec (2 * n)) :
      ThetaCGL.hash (square root) t (translate root i t 1 (blocks m)) =
        hash root i t (blocks m) := by
    simpa only [scale, one_mul, Prod.mk.eta] using Q.refinement ok one_ne_zero (blocks m)
  simp only [Collision, ThetaCGL.Collision, format, Function.Embedding.coeFn_mk,
    Function.Embedding.refl_apply, e]

theorem probability (A : PMF (BitVec (2 * n) × BitVec (2 * n))) :
    eventProb A (Collision root i t n) ≤
      eventProb (A.map (paths root i t n)) (TwoWalks (start t) (2 * n + 2) (2 * n + 2)) := by
  apply le_trans _ (ThetaCGL.probability (format Q ok n) _ t Q.binary ok A)
  exact eventProb_mono _ fun z => (equivalent n Q ok z).mp

omit Q ok in
/-- Asymptotic collision resistance at any specified input length sequence. -/
theorem secure {K : Nat → Type} [∀ j, Field (K j)] [∀ j, DecidableEq (K j)]
    [∀ j, Fintype (K j)] (size : Nat → Nat) (fourth : ∀ j, K j → K j)
    (imag : ∀ j, K j) (init : ∀ j, Point (K j)) (param : ∀ j, Parameters (fourth j) (imag j))
    (valid : ∀ j, State (init j) 1)
    (admissible : (∀ j, PMF (BitVec (2 * size j) × BitVec (2 * size j))) → Prop)
    (efficient : (∀ j, PMF (List (K j) × List (K j))) → Prop)
    (closed : ∀ A, admissible A → efficient fun j =>
      (A j).map (paths (fourth j) (imag j) (init j) (size j)))
    (hard : ∀ B, efficient B → Negligible fun j =>
      eventProb (B j) (TwoWalks (start (init j)) (2 * size j + 2) (2 * size j + 2)))
    (A : ∀ j, PMF (BitVec (2 * size j) × BitVec (2 * size j))) (h : admissible A) :
    Negligible fun j => eventProb (A j) (Collision (fourth j) (imag j) (init j) (size j)) :=
  Negligible.mono (fun j => probability _ (param j) (valid j) (A j)) (hard _ (closed A h))

end ThetaCGL.Quartic
