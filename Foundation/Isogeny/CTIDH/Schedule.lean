module

public import Foundation.Isogeny.CTIDH.Layout

/-!
# Public schedule of CTIDH Algorithm 2

Success bits are supplied for all batches. Bits of inactive batches are
ignored. Only active sets and active successes are recorded in the trace.
-/

@[expose] public section

namespace CTIDH

/-- One success tape, consumed in order, with one flag per batch per round. -/
abbrev Tape (b : ℕ) := List (Fin b → Bool)

/-- Active and successful batches of each visible round. -/
abbrev Trace (b : ℕ) := List (Finset (Fin b) × Finset (Fin b))

namespace Schedule

variable {b : ℕ}

/-- Indices of the nonempty public budgets. -/
def active (μ : Fin b → ℕ) := Finset.univ.filter (fun i => 0 < μ i)

/-- A success only counts if the batch is still active. -/
def paid (μ : Fin b → ℕ) (f : Fin b → Bool) (i : Fin b) := 0 < μ i ∧ f i = true

instance (μ : Fin b → ℕ) (f : Fin b → Bool) (i : Fin b) :
    Decidable (paid μ f i) := inferInstanceAs (Decidable (0 < μ i ∧ f i = true))

/-- Public update using truncated subtraction for inactive entries. -/
def spend (μ : Fin b → ℕ) (f : Fin b → Bool) (i : Fin b) :=
  if f i then μ i - 1 else μ i

theorem spend_if (μ : Fin b → ℕ) (f : Fin b → Bool) (i : Fin b) :
    spend μ f i = if paid μ f i then μ i - 1 else μ i := by
  unfold spend paid
  split_ifs <;> simp_all

/-- Public transcript up to completion or exhaustion of the tape. -/
def trace : (Fin b → ℕ) → Tape b → Trace b
  | _, [] => []
  | μ, f :: fs =>
    if μ = 0 then [] else
      (active μ, (active μ).filter (fun i => f i = true)) :: trace (spend μ f) fs

/-- Final budget. Additional rounds after completion have no effect. -/
def left (μ : Fin b → ℕ) (t : Tape b) := t.foldl spend μ

theorem left_count (μ : Fin b → ℕ) (t : Tape b) (i : Fin b) :
    left μ t i = μ i - t.countP (fun f => f i) := by
  induction t generalizing μ with
  | nil => simp [left]
  | cons f t ih =>
    change left (spend μ f) t i = _
    rw [ih, spend, List.countP_cons]
    split_ifs <;> omega

theorem left_perm (μ : Fin b → ℕ) {t u : Tape b} (p : t.Perm u) :
    left μ t = left μ u := by
  funext i
  rw [left_count, left_count, p.countP_eq]

/-- Every public budget has been discharged. -/
def Complete (μ : Fin b → ℕ) (t : Tape b) := left μ t = 0

theorem complete_iff (μ : Fin b → ℕ) (t : Tape b) :
    Complete μ t ↔ ∀ i, μ i ≤ t.countP (fun f => f i) := by
  simp [Complete, funext_iff, left_count, Nat.sub_eq_zero_iff_le]

theorem complete_perm (μ : Fin b → ℕ) {t u : Tape b} (p : t.Perm u) :
    Complete μ t ↔ Complete μ u := by rw [Complete, Complete, left_perm μ p]

/-- Enough successes to finish every batch, without looking at the key. -/
def full (μ : Fin b → ℕ) : Tape b :=
  List.replicate (Finset.univ.sup μ) (fun _ => true)

theorem full_complete (μ : Fin b → ℕ) : Complete μ (full μ) := by
  rw [complete_iff]
  intro i
  simpa [full, List.countP_replicate] using Finset.le_sup (f := μ) (Finset.mem_univ i)

end Schedule
end CTIDH
