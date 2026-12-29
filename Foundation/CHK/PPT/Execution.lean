module

public import Foundation.CHK.PPT.Machine

/-!
# Worst-case execution and exact output laws

Undefined requests invalidate the bound. Every branch of a coin is checked. The arbitrary
fallback in the total probability interpreter is unreachable in a certified computation.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability

/-- Partial reply function on machine cells. -/
abbrev Oracle := Cell → Option Cell

/-- Reject every external request in a local computation. -/
def closed : Oracle := fun _ => none

namespace Trace

/-- Output distribution with independent fair coins at each flip. -/
noncomputable def law (o : Oracle) : Trace → PMF Cell
  | .ret x => PMF.pure x
  | .step p => p.law o
  | .flip k => sampleBit.bind fun b => (k b).law o
  | .ask q k => (k ((o q).getD .nil)).law o

/-- Check the path budget for both coin outcomes and require every call to be defined. -/
def Within (o : Oracle) (t : Trace) (n : Nat) : Prop :=
  match t with
  | .ret _ => True
  | .step p => 0 < n ∧ p.Within o (n - 1)
  | .flip k => 0 < n ∧ ∀ b, (k b).Within o (n - 1)
  | .ask q k => 0 < n ∧ ∃ r, o q = some r ∧ (k r).Within o (n - 1)

variable {o : Oracle} {p : Trace} {m n : Nat}

theorem Within.mono (h : Within o p n) (le : n ≤ m) : Within o p m := by
  induction p generalizing n m with
  | ret => trivial
  | step _ ih => exact ⟨lt_of_lt_of_le h.1 le, ih h.2 (by omega)⟩
  | flip _ ih => exact ⟨lt_of_lt_of_le h.1 le, fun b => ih b (h.2 b) (by omega)⟩
  | ask _ _ ih =>
    obtain ⟨hn, r, hr, hp⟩ := h
    exact ⟨by omega, r, hr, ih r hp (by omega)⟩

theorem law_bind (o : Oracle) (p : Trace) (k : Cell → Trace) :
    (p.bind k).law o = (p.law o).bind fun a => (k a).law o := by
  induction p with
  | ret => simp [bind, law]
  | step _ ih => exact ih
  | flip _ ih => simp only [bind, law, ih, PMF.bind_bind]
  | ask _ _ ih => exact ih _

theorem Within.bind {k : Cell → Trace} (h : Within o p n)
    (hk : ∀ x ∈ (p.law o).support, Within o (k x) m) : Within o (p.bind k) (n + m) := by
  induction p generalizing n with
  | ret x =>
    exact (hk x (by simp [law])).mono (Nat.le_add_left _ _)
  | step p ih =>
    obtain ⟨hn, hp⟩ := h
    exact ⟨by omega, (ih hp hk).mono (by omega)⟩
  | flip f ih =>
    obtain ⟨hn, hf⟩ := h
    refine ⟨by omega, fun b => (ih b (hf b) ?_).mono (by omega)⟩
    intro x hx
    apply hk
    rw [law, PMF.mem_support_bind_iff]
    exact ⟨b, by simp [sampleBit, uniform], hx⟩
  | ask q k ih =>
    obtain ⟨hn, r, hr, hp⟩ := h
    rw [law, hr, Option.getD_some] at hk
    exact ⟨by omega, r, hr, (ih r hp hk).mono (by omega)⟩

theorem Within.closed_intercept (h : Within closed p n) (f k : Cell → Trace) :
    ((p.bind k).intercept f) = p.bind (fun a => (k a).intercept f) := by
  induction p generalizing n with
  | ret => rfl
  | step _ ih => exact congrArg Trace.step (ih h.2)
  | flip _ ih => exact congrArg Trace.flip (funext fun b => ih b (h.2 b))
  | ask => simp [Within, closed] at h

theorem Within.local_eq (h : Within closed p n) (o : Oracle) :
    Within o p n ∧ p.law o = p.law closed := by
  induction p generalizing n with
  | ret => exact ⟨trivial, rfl⟩
  | step _ ih => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
  | flip _ ih =>
    exact ⟨⟨h.1, fun b => (ih b (h.2 b)).1⟩,
      congrArg (PMF.bind sampleBit) (funext fun b => (ih b (h.2 b)).2)⟩
  | ask => simp [Within, closed] at h

end Trace

/-- An all-path time certificate and the exact law for this very execution. -/
structure Runs (o : Oracle) (t : Trace) (n : Nat) (μ : PMF Cell) : Prop where
  /-- Worst-case transition bound for this oracle. -/
  time : t.Within o n
  /-- The output distribution agrees exactly with the specification. -/
  result : t.law o = μ

namespace Runs

variable {o : Oracle} {p : Trace} {m n : Nat} {μ : PMF Cell}

theorem mono (h : Runs o p n μ) (le : n ≤ m) : Runs o p m μ := ⟨h.time.mono le, h.result⟩

theorem ret (o : Oracle) (x : Cell) (n : Nat := 0) : Runs o (.ret x) n (PMF.pure x) :=
  ⟨trivial, rfl⟩

theorem step (h : Runs o p n μ) : Runs o (.step p) (n + 1) μ :=
  ⟨⟨Nat.succ_pos _, h.time⟩, h.result⟩

theorem localize (h : Runs closed p n μ) (o : Oracle) : Runs o p n μ :=
  ⟨(h.time.local_eq o).1, (h.time.local_eq o).2.trans h.result⟩

theorem bind {X : Type} {law : PMF X} {e : X → Cell} {k : Cell → Trace} {f : X → PMF Cell}
    (h : Runs o p n (law.map e)) (hk : ∀ x, Runs o (k (e x)) m (f x)) :
    Runs o (p.bind k) (n + m) (law.bind f) := by
  constructor
  · apply h.time.bind
    rw [h.result]
    intro x hx
    obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact (hk y).time
  · rw [Trace.law_bind, h.result, PMF.bind_map]
    exact congrArg (PMF.bind law) (funext fun x => (hk x).result)

theorem thenDo {x : Cell} {k : Cell → Trace} {ν : PMF Cell}
    (h : Runs o p n (PMF.pure x)) (hk : Runs o (k x) m ν) :
    Runs o (p.bind k) (n + m) ν := by
  constructor
  · apply h.time.bind
    simpa only [h.result, PMF.mem_support_pure_iff, forall_eq] using hk.time
  · rw [Trace.law_bind, h.result, PMF.pure_bind, hk.result]

end Runs
end CHK.PPT
