module

public import Foundation.SQIsign.PPT.Model

/-!
# Composing uniform finite programs

The intermediate distribution is supported on typed machine values even when
its probabilities differ from the ideal ones. This ensures that a downstream
time certificate also covers rare branches of an approximate sampler.
-/

@[expose] public section

namespace SQIsign.Reduction

open CHK.PPT Foundation.Probability FiatShamir
open scoped ENNReal
noncomputable section

variable {X Y Z : Type} {n : Nat} {a b : ℝ≥0∞} {μ ν : PMF X}

theorem bind_close (h : Close μ ν a) {f g : X → PMF Y}
    (k : ∀ x, Close (f x) (g x) b) : Close (μ.bind f) (ν.bind g) (a + b) := by
  intro D _
  apply (probabilityGap.triangle _ (winProb ((ν.bind f).bind D)) _).trans
  have e := h (fun x => (f x).bind D) trivial
  simp only [observerGap, winProb, PMF.bind_bind] at e ⊢
  apply add_le_add e
  have s := fun x => k x D trivial
  simp only [observerGap, probabilityGap, max_le_iff, tsub_le_iff_left] at s ⊢
  rw [eventProb_bind_eq, eventProb_bind_eq]
  exact ⟨mean_le_loss ν (fun x _ => (s x).1), mean_le_loss ν (fun x _ => (s x).2)⟩

/-- A run at the clock computed from its own syntax. -/
def Run (n : Nat) (p : Code) (input : Cell) (out : X → Cell) (ideal : PMF X)
    (error : ℝ≥0∞) : Prop :=
  ∃ actual : PMF X, Runs closed (p.run n input) (p.time n) (actual.map out) ∧
    Close actual ideal error

namespace Run

variable {p q : Code} {input : Cell} {e : X → Cell} {d : Y → Cell}

theorem exact (h : Runs closed (p.run n input) (p.time n) (μ.map e)) :
    Run n p input e μ 0 := ⟨μ, h, ObserverBound.of_eq _ rfl⟩

theorem result (h : Run n p input e μ a) :
    (p.run n input).Within closed (p.time n) ∧
      Close ((p.run n input).law closed) (μ.map e) a := by
  obtain ⟨actual, hr, he⟩ := h
  rw [hr.result]
  exact ⟨hr.time, he.bind (PMF.pure ∘ e) (fun _ _ => trivial)⟩

theorem map (h : Run n p input e μ a) (f : X → Y) (hd : ∀ x, d (f x) = e x) :
    Run n p input d (μ.map f) a := by
  obtain ⟨actual, hr, he⟩ := h
  refine ⟨actual.map f, ?_, he.bind (PMF.pure ∘ f) (fun _ _ => trivial)⟩
  simpa only [PMF.map_comp, Function.comp_def, hd] using hr

theorem seq (h : Run n p input e μ a) {f : X → PMF Y}
    (k : ∀ x, Run n q (e x) d (f x) b) :
    Run n (.seq p q) input d (μ.bind f) (a + b) := by
  obtain ⟨actual, hr, he⟩ := h
  unfold Run at k
  choose g hg using k
  refine ⟨actual.bind g, ?_, bind_close he (fun x => (hg x).2)⟩
  rw [Code.run, Code.time, PMF.map_bind]
  exact Runs.step (hr.bind fun x => (hg x).1)

/-- Pairing executes both subprograms afresh on the same immutable input. -/
theorem pair (h : Run n p input e μ a) {ξ : PMF Y}
    (k : Run n q input d ξ b) :
    Run n (.pair p q) input (fun z : X × Y => .pair (e z.1) (d z.2))
      (μ.bind fun x => ξ.map (Prod.mk x)) (a + b) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  refine ⟨u.bind fun x => v.map (Prod.mk x), ?_, bind_close eu
    (fun x => ev.bind (PMF.pure ∘ Prod.mk x) fun _ _ => trivial)⟩
  rw [Code.run, Code.time, PMF.map_bind]
  apply Runs.step
  apply hu.bind
  intro x
  rw [PMF.map_comp]
  exact hv.bind (m := 0) (f := fun y => PMF.pure (.pair (e x) (d y)))
    (fun _ => Runs.ret _ _ 0)

/-- Keep the input next to the result for a later call. -/
theorem keep (h : Run n p input e μ a) :
    Run n (.pair .input p) input (fun x => .pair input (e x)) μ a := by
  have idRun : Run n .input input (fun _ : Unit => input) (PMF.pure ()) 0 := by
    apply exact
    rw [PMF.pure_map]
    exact (Runs.ret _ _ 0).step
  have r := (idRun.pair h).map (d := fun x => .pair input (e x)) Prod.snd (fun _ => rfl)
  rw [PMF.pure_bind, PMF.map_comp, zero_add] at r
  exact (PMF.map_id μ) ▸ (show Run n (.pair .input p) input
    (fun x => .pair input (e x)) (μ.map id) a from r)

end Run
end
end SQIsign.Reduction
