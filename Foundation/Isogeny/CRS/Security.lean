module

public import Foundation.Isogeny.CRS.Protocol
public import Foundation.Crypto.Semantics.Probability.FiniteObserverVariation
public import Foundation.Crypto.Semantics.Asymptotic.Negligible

/-!
# Passive CRS security under IWD and CGA-DDH

A replacement test discards the third input curve. Its sampling error is paid
twice. The DDH test and both walk tests are explicit randomized functions.
-/

@[expose] public section

namespace CRS

open Foundation.Probability
open scoped ENNReal
noncomputable section

variable {P : Parameters} {V : Graph P} {X : Type}

/-- A public j-invariant pair and an optional result of the peer-side walk. -/
abbrev View (P : Parameters) := CSIDH.View (ZMod P.p)

/-- A randomized test on triples of vertices. -/
abbrev Test (X : Type) := CSIDH.Triple X → PMF Bool

/-- Present the invariants of a challenge from the graph to the protocol test. -/
def observe (V : Graph P) (D : View P → PMF Bool) : Test V.Vertex :=
  fun z => D (z.1.val, z.2.1.val, some z.2.2.val)

/-- Replace the third curve by an independent sample. -/
def replace (μ : PMF X) (D : Test X) : Test X :=
  fun z => μ.bind fun y => D (z.1, z.2.1, y)

private theorem redraw (W G : PMF (CSIDH.Triple X)) (D : Test X)
    (μ ν : PMF X) {δ : ℝ≥0∞} (h : ObserverBound (fun _ => True) μ ν δ) :
    observerGap G W (replace ν D) ≤ δ + (observerGap W G (replace μ D) + δ) := by
  have aux (U : PMF (CSIDH.Triple X)) :
      probabilityGap (eventProb (U.bind (replace μ D)) (· = true))
        (eventProb (U.bind (replace ν D)) (· = true)) ≤ δ := by
    unfold replace
    rw [PMF.bind_comm U μ, PMF.bind_comm U ν]
    exact h _ trivial
  unfold observerGap
  apply (probabilityGap.triangle _ (eventProb (G.bind (replace μ D)) (· = true)) _).trans
  apply add_le_add
  · rw [probabilityGap.comm]
    exact aux G
  apply (probabilityGap.triangle _ (eventProb (W.bind (replace μ D)) (· = true)) _).trans
  rw [probabilityGap.comm (eventProb (G.bind (replace μ D)) (· = true))]
  exact add_le_add le_rfl (aux W)

namespace Engine

variable [MulAction P.Group V.Vertex] (E : Engine V)

/-- A passive session with two independent private walks. -/
def game (real : Bool) : PMF (View P) :=
  V.sample.bind fun s => V.sample.bind fun t =>
    if real then PMF.pure (E.key s, E.key t, E.derive s (E.key t))
    else (uniform V.Vertex).map fun z => (E.key s, E.key t, some z.val)

/-- The actual key-distinguishing advantage. -/
def advantage (D : View P → PMF Bool) := observerGap (E.game true) (E.game false) D

/-- A triple produced by multiplying two independently chosen classes. -/
def law (V : Graph P) [MulAction P.Group V.Vertex] (μ : PMF P.Group) :=
  μ.bind fun a => μ.map fun b => (a • V.base, b • V.base, (a * b) • V.base)

/-- The IWD advantage compares two complete squares, retaining the product. -/
def iwd (T : Test V.Vertex) :=
  letI := E.finite
  observerGap (law V V.distribution) (law V (uniform P.Group)) T

/-- CGA-DDH with uniformly sampled classes. -/
def ddh (T : Test V.Vertex) :=
  letI := E.finite
  CSIDH.ddh P.Group V.base T

theorem real (D : View P → PMF Bool) :
    (E.game true).bind D = (law V V.distribution).bind (observe V D) := by
  simp only [game, ↓reduceIte, PMF.bind_bind, PMF.pure_bind, shared]
  simp only [key_eq, law, PMF.bind_bind,
    Graph.distribution, PMF.bind_map, Function.comp_def, observe]

theorem random (D : View P → PMF Bool) :
    (E.game false).bind D =
      (law V V.distribution).bind (replace (uniform V.Vertex) (observe V D)) := by
  simp only [game, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.bind_map, key_eq, law,
    Graph.distribution, Function.comp_def, replace, observe]

theorem uniform_ddh (T : Test V.Vertex) :
    letI := E.finite
    let G := law V (uniform P.Group)
    E.ddh T = probabilityGap (eventProb (G.bind T) (· = true))
      (eventProb (G.bind (replace (uniform V.Vertex) T)) (· = true)) := by
  let := E.finite
  simp only [ddh, CSIDH.ddh, CSIDH.triples, observerGap, Bool.false_eq_true, ↓reduceIte,
    CSIDH.uniform_curve _ E.regular, PMF.bind_bind, PMF.pure_bind, law, PMF.bind_map,
    Function.comp_def, replace]

/-- Finite reduction. An exact uniform sampler makes δ zero. -/
theorem bound (D : View P → PMF Bool) (μ : PMF V.Vertex) {δ : ℝ≥0∞}
    (sampling : ObserverBound (fun _ => True) μ (uniform V.Vertex) δ) :
    E.advantage D ≤ E.iwd (observe V D) +
      (E.ddh (observe V D) + (δ + (E.iwd (replace μ (observe V D)) + δ))) := by
  let := E.finite
  let T := observe V D
  let W := law V V.distribution
  let G := law V (uniform P.Group)
  rw [advantage, observerGap, real, random, E.uniform_ddh]
  apply (probabilityGap.triangle _ (eventProb (G.bind T) (· = true)) _).trans
  apply add_le_add le_rfl
  apply (probabilityGap.triangle _
    (eventProb (G.bind (replace (uniform V.Vertex) T)) (· = true)) _).trans
  exact add_le_add le_rfl (redraw W G T μ _ sampling)

/-- Exact statistical cost for an arbitrary auxiliary curve sampler. -/
theorem variation (D : View P → PMF Bool) (μ : PMF V.Vertex) :
    let δ := ENNReal.ofReal (finiteVariation μ (uniform V.Vertex))
    E.advantage D ≤ E.iwd (observe V D) +
      (E.ddh (observe V D) + (δ + (E.iwd (replace μ (observe V D)) + δ))) :=
  E.bound D μ (all_observers_bound _ _)

end Engine

/-- One family member, retaining the exact action and arithmetic interfaces. -/
structure Scheme where
  /-- Ordinary Frobenius parameters. -/
  P : Parameters
  /-- Walk table and valid invariants. -/
  V : Graph P
  /-- Action of the ideal class group. -/
  [action : MulAction P.Group V.Vertex]
  /-- Arithmetic for one step. -/
  engine : Engine V

attribute [instance] Scheme.action

variable (S : ℕ → Scheme)

/-- A family of protocol tests. -/
abbrev Observer := ∀ n, View (S n).P → PMF Bool

/-- A family of tests on the underlying graph. -/
abbrev GraphTest := ∀ n, Test (S n).V.Vertex

/-- Passive session-key indistinguishability. Only the two specific graph-test
transformations require class membership, including the auxiliary sampler. -/
theorem secure (allowed : Observer S → Prop) (graph : GraphTest S → Prop)
    (μ : ∀ n, PMF (S n).V.Vertex)
    {δ : ℕ → ℝ≥0∞}
    (cost : Negligible δ)
    (sample : ∀ n, ObserverBound (fun _ => True) (μ n) (uniform (S n).V.Vertex) (δ n))
    (decision : ∀ T, graph T → Negligible (fun n => (S n).engine.ddh (T n)))
    (mixing : ∀ T, graph T → Negligible (fun n => (S n).engine.iwd (T n)))
    (direct : ∀ D, allowed D → graph (fun n => observe (S n).V (D n)))
    (aux : ∀ D, allowed D → graph (fun n => replace (μ n) (observe (S n).V (D n)))) :
    ∀ D, allowed D → Negligible (fun n => (S n).engine.advantage (D n)) := by
  intro D h
  exact Negligible.mono (fun n => (S n).engine.bound (D n) (μ n) (sample n))
    ((mixing _ (direct D h)).add ((decision _ (direct D h)).add
      (cost.add ((mixing _ (aux D h)).add cost))))

end
end CRS
