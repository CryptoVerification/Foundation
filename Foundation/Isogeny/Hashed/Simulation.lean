module

public import Foundation.Isogeny.Hashed.Game
public import Foundation.QROM.Visits

/-!
# Simulation from a decision predicate

A row is one classical request without its shared secret. Randomize the
unique matching point in every such row using an independent table. The
quantum hash can then be evaluated with a predicate on the input, and the
classical oracle uses only the row index.
-/

@[expose] public section

namespace Isogeny.Hashed

open QROM FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

/-- Public address checks and classical request routing. -/
structure Routing (I U R : Type) where
  /-- Test whether a hash input contains the correct shared value. -/
  select : I → Option U
  /-- A classical request names a row or fails. -/
  route : R → Option U

namespace Routing

variable {I U R D W : Type} [Fintype I] [Fintype U] [Fintype D] [Fintype W]
  {b q : Nat} (s : Routing I U R)

/-- A function of public coins and the decision predicate. -/
def mix (H : I → BitVec b) (J : U → BitVec b) (i : I) : BitVec b :=
  Option.elim (s.select i) (H i) J

/-- Classical replies use no coherent query. -/
def answer (J : U → BitVec b) (r : R) := (s.route r).map J

/-- Distribution of one measured address using only random functions, the
public adversary and the supplied decision predicate. -/
def sample (A : Adversary I D R W b q) : PMF (Option I) :=
  (uniform (I → BitVec b)).bind fun H =>
    (uniform (U → BitVec b)).bind fun J =>
      (uniform (D → BitVec b)).bind fun c =>
        (Decision.close (s.answer J) (A.run c)).measured (s.mix H J)
          (fun _ => PMF.pure false) A.idle q (Decision.budget _ _ _ (A.budget c))

/-- An address is checked by the decision predicate exactly when the
classical request refers to that hash entry. -/
structure Exact (L : Locations I D R) (t : U ↪ I) : Prop where
  /-- Completeness and uniqueness of the routing check. -/
  select : ∀ i u, s.select i = some u ↔ t u = i
  /-- Every valid response is covered, even on malicious inputs. -/
  lookup : ∀ r, L.lookup r = (s.route r).map t

variable {s} {L : Locations I D R} {t : U ↪ I}

namespace Exact

variable (e : s.Exact L t)
include e

omit [Fintype I] [Fintype U] [Fintype D] in
theorem oracle_eq (H : I → BitVec b) (J : U → BitVec b) :
    patch t H J = s.mix H J := by
  funext i
  unfold mix
  cases h : s.select i with
  | some u =>
    have ht := (e.select i u).mp h
    rw [← ht, patch_hit]
    rfl
  | none =>
    have miss : marked t i = false := by
      simp only [marked, decide_eq_false_iff_not]
      rintro ⟨u, hu⟩
      cases (h.symm.trans ((e.select i u).mpr hu))
    exact (patch_miss t H J i miss).symm

omit [Fintype I] [Fintype U] [Fintype D] in
theorem answer_eq (H : I → BitVec b) (J : U → BitVec b) :
    L.respond (patch t H J) = s.answer J := by
  funext r
  rw [Locations.respond, e.lookup, answer]
  cases s.route r <;> simp

/-- Reducing a whole family of test addresses to a single measured input.
The sampling code does not receive the secret map t or the test addresses. -/
theorem visits (A : Adversary I D R W b q) :
    L.visits A = ((q + 1 : Nat) : ℝ≥0∞) * ∑ d, s.sample A (some (L.test d)) := by
  have h := refresh t (fun (H : I → BitVec b) (_ : U → BitVec b) =>
    mean (uniform (D → BitVec b)) fun c =>
      Decision.weight (L.respond H) H (ket A.idle) (A.run c) (marked L.test))
  simp only [e.answer_eq] at h
  simp only [e.oracle_eq] at h
  apply h.trans
  have coord (i : I) : s.sample A (some i) =
      mean (uniform (I → BitVec b)) fun H =>
        mean (uniform (U → BitVec b)) fun J =>
          mean (uniform (D → BitVec b)) fun c =>
          (Decision.close (s.answer J) (A.run c)).measured (s.mix H J)
            (fun _ => PMF.pure false) A.idle q (Decision.budget _ _ _ (A.budget c)) (some i) := by
    simp only [sample, PMF.bind_apply, mean, Kernel.wp, Kernel.state]
  simp only [coord, ← mean_sum, scale, Finset.mul_sum, Program.measured_eq]
  apply congrArg (mean _)
  funext H
  apply congrArg (mean _)
  funext J
  apply congrArg (mean _)
  funext c
  apply Program.exposure_split (s.mix H J) (fun _ : Unit => PMF.pure false)
    L.test (marked L.test) (by simp [marked])

end Exact
end Routing
end
end Isogeny.Hashed
