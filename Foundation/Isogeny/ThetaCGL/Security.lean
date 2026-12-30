module

public import Foundation.Isogeny.ThetaCGL.Graph

/-!
# Collision games for Theta-CGL

The first theorem retains the kernel coordinates throughout the walk.
The second projects to CGL darts and charges paths through exceptional
source vertices separately. Both allow arbitrary joint input distributions.
-/

@[expose] public section

namespace ThetaCGL

open CGL (Curve Format)
open Foundation.Probability
open scoped ENNReal

variable {F M D : Type} [Field F] (fmt : Format F M D) (sqrt : F → F) (t : Point F)

/-- Collision of normalized level-two theta null points. -/
def Collision (z : M × M) : Prop := z.1 ≠ z.2 ∧
  fmt.output (hash sqrt t (fmt.encode z.1)) = fmt.output (hash sqrt t (fmt.encode z.2))

/-- Two different nonbacktracking walks in the same starting equation,
ending at curves with the same j-invariant. The witness uses the actual
kernel roots. No theta representation or sign convention is supplied. -/
def TwoWalks (E : Curve F) (low high : Nat) (w : List F × List F) : Prop :=
  w.1 ≠ w.2 ∧ w.1.length ∈ Set.Icc low high ∧ w.2.length ∈ Set.Icc low high ∧
    Legal E w.1 ∧ Legal E w.2 ∧ (follow E w.1).digest = (follow E w.2).digest

/-- Both public evaluations with their two pending quotients. -/
def paths (z : M × M) : List F × List F :=
  (kernels sqrt t 1 (fmt.encode z.1), kernels sqrt t 1 (fmt.encode z.2))

/-- The first equation, supplied as the public input to the graph game. -/
def start : Curve F := legendre 1 (lambda t)

/-- Kernel sequences projected to the standard oriented-edge labels. -/
def darts (z : M × M) : List F × List F :=
  let w := paths fmt sqrt t z
  (project (start t) w.1, project (start t) w.2)

/-- A walk uses a source equation with exceptional automorphisms. -/
def Exceptional (z : M × M) : Prop :=
  let w := paths fmt sqrt t z
  ¬ (Clean (start t) w.1 ∧ Clean (start t) w.2)

private theorem range {n a b : Nat} (h : n ∈ Set.Icc a b) :
    n + 2 ∈ Set.Icc (a + 2) (b + 2) :=
  ⟨Nat.add_le_add_right h.1 _, Nat.add_le_add_right h.2 _⟩

variable [Fintype F] [DecidableEq F] (P : Parameters sqrt) (ok : State t 1)
include P ok

theorem transfer (z : M × M) (h : Collision fmt sqrt t z) :
    TwoWalks (start t) (fmt.low + 2) (fmt.high + 2) (paths fmt sqrt t z) := by
  refine ⟨fun e => h.1 (fmt.encode.injective (P.injective ok e)), ?_, ?_,
    P.legal ok _, P.legal ok _, ?_⟩
  · simp only [paths, length]
    exact range (fmt.length _)
  · simp only [paths, length]
    exact range (fmt.length _)
  · simp only [paths, start, P.endpoint ok, fmt.output.injective h.2]

/-- Every collision gives an accepting graph witness, without a probability loss. -/
theorem probability (A : PMF (M × M)) :
    eventProb A (Collision fmt sqrt t) ≤
      eventProb (A.map (paths fmt sqrt t))
        (TwoWalks (start t) (fmt.low + 2) (fmt.high + 2)) := by
  rw [eventProb_map]
  exact eventProb_mono A (transfer fmt sqrt t P ok)

/-- Project to the ordinary CGL graph only on paths with unambiguous labels. -/
theorem standard_bound (A : PMF (M × M)) :
    eventProb A (Collision fmt sqrt t) ≤
      eventProb (A.map (darts fmt sqrt t))
        (CGL.Diamond (start t).digest (fmt.low + 2) (fmt.high + 2)) +
      eventProb A (Exceptional fmt sqrt t) := by
  rw [eventProb_map]
  apply le_trans _ (eventProb_or_le _ _ _)
  apply eventProb_mono
  intro z h
  by_cases bad : Exceptional fmt sqrt t z
  · exact Or.inr bad
  obtain ⟨ca, cb⟩ := not_not.mp bad
  obtain ⟨ne, ha, hb, a, b, he⟩ := transfer fmt sqrt t P ok z h
  left
  refine ⟨fun e => ne (ca.injective a b P.odd ok.2.2 e), ?_, ?_, _,
    ca.walk a P.odd ok.2.2 none (Or.inl rfl), ?_⟩
  · unfold darts
    rw [project_length]
    exact ha
  · unfold darts
    rw [project_length]
    exact hb
  · rw [he]
    exact cb.walk b P.odd ok.2.2 none (Or.inl rfl)

omit P ok in
/-- Asymptotic transfer for any class closed under the two public evaluations.
The assumption concerns kernel-labelled walks, including any exceptional vertices. -/
theorem secure {K X Y : Nat → Type} [∀ n, Field (K n)] [∀ n, Fintype (K n)]
    [∀ n, DecidableEq (K n)] (format : ∀ n, Format (K n) (X n) (Y n))
    (root : ∀ n, K n → K n) (init : ∀ n, Point (K n))
    (param : ∀ n, Parameters (root n)) (valid : ∀ n, State (init n) 1)
    (admissible : (∀ n, PMF (X n × X n)) → Prop)
    (efficient : (∀ n, PMF (List (K n) × List (K n))) → Prop)
    (closed : ∀ A, admissible A → efficient fun n =>
      (A n).map (paths (format n) (root n) (init n)))
    (hard : ∀ B, efficient B → Negligible fun n =>
      eventProb (B n) (TwoWalks (start (init n)) ((format n).low + 2) ((format n).high + 2)))
    (A : ∀ n, PMF (X n × X n)) (h : admissible A) :
    Negligible fun n => eventProb (A n) (Collision (format n) (root n) (init n)) :=
  Negligible.mono (fun n => probability _ _ _ (param n) (valid n) (A n)) (hard _ (closed A h))

end ThetaCGL
