module

public import Foundation.Isogeny.CTIDH.Action

/-!
# CTIDH action evaluation, public traces, and agreement
-/

@[expose] public section

namespace CTIDH.Layout
open Schedule

variable {L : Layout} {X G : Type} [CommGroup G] [MulAction G X]

/-- Run Algorithm 2 up to completion or tape exhaustion, recording only
the active batch indices and the public success flags. -/
def run (g : L.Classes G) (pick : L.Picks) :
    L.State X → Tape L.batches → Trace L.batches × Option X
  | s, [] => ([], if s.budget = 0 then some s.point else none)
  | s, f :: fs =>
    if s.budget = 0 then ([], some s.point) else
      let tail := run g pick (s.step pick f g) fs
      ((active s.budget, (active s.budget).filter (fun i => f i = true)) :: tail.1, tail.2)

theorem trace_eq (g : L.Classes G) (pick : L.Picks) (s : L.State X) (t : Tape L.batches) :
    (run g pick s t).1 = trace s.budget t := by
  induction t generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [run, trace]
    split
    · rfl
    · simp only [ih]
      rfl

theorem trace_independent (g : L.Classes G) (p q : L.Picks)
    (a b : L.Secret) (x y : X) (t : Tape L.batches) :
    (run g p (start a x) t).1 = (run g q (start b y) t).1 := by
  rw [trace_eq, trace_eq]
  rfl

theorem trace_law (g : L.Classes G) (p : L.Picks) (a : L.Secret) (x : X)
    (tapes : PMF (Tape L.batches)) :
    tapes.map (fun t => (run g p (start a x) t).1) = tapes.map (trace L.radius) := by
  simp_rw [trace_eq]
  rfl

theorem output_eq (g : L.Classes G) (pick : L.Picks) (s : L.State X) (t : Tape L.batches)
    (h : s.Fits) :
    (run g pick s t).2 = if left s.budget t = 0 then some (s.target g) else none := by
  induction t generalizing s with
  | nil =>
    rw [run]
    change (if s.budget = 0 then some s.point else none) =
      if s.budget = 0 then some (s.target g) else none
    split
    · rw [s.done g h ‹_›]
    · rfl
  | cons f fs ih =>
    rw [run]
    split
    · rename_i hz
      have hc : left s.budget (f :: fs) = 0 := by
        rw [hz]
        exact (complete_iff _ _).mpr (by simp)
      rw [if_pos hc, s.done g h hz]
    · exact (ih _ (s.step_fits pick f g h)).trans (by
        rw [s.step_target pick f g]
        rfl)

theorem run_perm (g : L.Classes G) (pick pick' : L.Picks) (a : L.Secret) (x : X)
    {t u : Tape L.batches} (h : t.Perm u) :
    (run g pick (start a x) t).2 = (run g pick' (start a x) u).2 := by
  rw [output_eq _ _ _ _ (State.start_fits _ _), output_eq _ _ _ _ (State.start_fits _ _),
    left_perm _ h]

theorem run_complete (g : L.Classes G) (pick : L.Picks) (a : L.Secret) (x : X)
    (t : Tape L.batches) (h : Complete L.radius t) :
    (run g pick (start a x) t).2 = some (key g a • x) := by
  rw [output_eq _ _ _ _ (State.start_fits _ _),
    if_pos (show left (start a x).budget t = 0 from h)]
  rfl

/-- Evaluation plan consisting of a selection policy and enough successes. -/
structure Plan (L : Layout) where
  /-- Any legal choice of the next signed prime. -/
  pick : L.Picks
  /-- Public success flags. -/
  tape : Tape L.batches
  /-- Each batch receives sufficiently many successes. -/
  complete : Complete L.radius tape

/-- A deterministic reference schedule. -/
def reference (L : Layout) : L.Plan :=
  ⟨L.defaultPicks, full L.radius, full_complete L.radius⟩

/-- Extract the result from a verified complete execution. -/
def evaluate (g : L.Classes G) (p : L.Plan) (a : L.Secret) (x : X) : X :=
  (run g p.pick (start a x) p.tape).2.get (by rw [run_complete _ _ _ _ _ p.complete]; rfl)

theorem evaluate_eq (g : L.Classes G) (p : L.Plan) (a : L.Secret) (x : X) :
    evaluate g p a x = key g a • x := by
  simp [evaluate, run_complete _ _ _ _ _ p.complete]

theorem agreement (g : L.Classes G) (pa pb qa qb : L.Plan) (a b : L.Secret) (x : X) :
    evaluate g qa a (evaluate g pb b x) = evaluate g qb b (evaluate g pa a x) := by
  simp only [evaluate_eq, ← mul_smul, mul_comm (key g a)]

end CTIDH.Layout
