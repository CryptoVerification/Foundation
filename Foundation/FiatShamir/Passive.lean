module

public import Foundation.FiatShamir.Programming

/-!
# Guessing the decisive hash query

The last slot covers a submission at an address never queried before. The first
stage fixes the commitment and private continuation before the verifier samples.
-/

@[expose] public section

namespace FiatShamir.Sigma

open CryptoOracle.RandomOracle Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable (S : Sigma) {M : Type}

/-- First stage output of a passive impersonator. Missing output means abort. -/
abbrev Plan := Option (S.Commitment × (S.Challenge → PMF (Option S.Response)))

/-- Independent verifier challenge after the first stage. -/
def test (x : S.Statement) : S.Plan → PMF Bool
  | none => PMF.pure false
  | some (a, k) => (uniform S.Challenge).bind fun c =>
    (k c).bind fun r => PMF.pure (r.any (S.check x a c))

/-- Guess an index among public hash requests, including final verification.
The response is read from replay, and checked again under the selected commitment. -/
def pick (x : S.Statement) :
    S.Forger M → S.Cache M → List M → List S.Transcript → Nat → PMF S.Plan
  | .submit _ σ, _, _, _, _ => PMF.pure (some (σ.1, fun _ => PMF.pure (some σ.2)))
  | .draw μ k, t, log, ts, n => μ.bind fun y => pick x (k y) t log ts n
  | .hash i k, t, log, ts, 0 => PMF.pure (some (i.1, fun c =>
    (S.replay x (k c) ((i, c) :: t) log ts).bind fun o => PMF.pure (o.map Prod.snd)))
  | .hash i k, t, log, ts, n + 1 =>
    (oracle t i).bind fun z => pick x (k z.2) z.1 log ts n
  | .sign _ _, _, _, [], _ => PMF.pure none
  | .sign m k, t, log, (a, c, r) :: ts, n =>
    if t.lookup (a, m) = none then pick x (k (a, r)) (((a, m), c) :: t) (m :: log) ts n
    else PMF.pure none

/-- Success at an address not yet assigned at this point in the interaction. -/
def newAt (t : S.Cache M) : S.Result M → Prop
  | none => False
  | some (i, _) => t.lookup i = none

private theorem branch (x : S.Statement) (p : S.Forger M) (t : S.Cache M)
    (log : List M) (ts : List S.Transcript) (i : S.Address M) (c : S.Challenge) :
    let μ := S.replay x p ((i, c) :: t) log ts
    eventProb μ (S.newAt t) ≤
      winProb (μ.bind fun o => PMF.pure ((o.map Prod.snd).any (S.check x i.1 c))) +
      eventProb μ (S.newAt ((i, c) :: t)) := by
  intro μ
  rw [← show eventProb μ (fun o => (o.map Prod.snd).any (S.check x i.1 c) = true) =
      winProb (μ.bind fun o => PMF.pure ((o.map Prod.snd).any (S.check x i.1 c))) from
    (eventProb_map μ (fun o => (o.map Prod.snd).any (S.check x i.1 c)) (· = true)).symm]
  refine le_trans ?_ (eventProb_or_le _ _ _)
  apply eventProb_mono_of_support
  rintro (_ | ⟨j, r⟩) ho hn
  · exact hn.elim
  by_cases eq : j = i
  · subst j
    left
    exact (S.replay_valid x p _ log ts i r ho).2 c (by simp)
  · right
    simpa [newAt, List.lookup_cons, beq_eq_false_iff_ne.mpr eq] using hn

private theorem signed (x : S.Statement) (p : S.Forger M) (t : S.Cache M)
    (log : List M) (ts : List S.Transcript) (i : S.Address M) (c : S.Challenge) :
    let μ := S.replay x p ((i, c) :: t) (i.2 :: log) ts
    eventProb μ (S.newAt t) ≤ eventProb μ (S.newAt ((i, c) :: t)) := by
  intro μ
  apply eventProb_mono_of_support
  rintro (_ | ⟨j, r⟩) ho hn
  · exact hn.elim
  have ne : j ≠ i := by
    rintro rfl
    exact (S.replay_valid x p _ _ ts _ r ho).1 (by simp)
  simpa [newAt, List.lookup_cons, beq_eq_false_iff_ne.mpr ne] using hn

/-- Union bound over hash positions, without assuming distinct queries. -/
theorem slots (x : S.Statement) (p : S.Forger M) (t : S.Cache M)
    (log : List M) (ts : List S.Transcript) (h q : Nat) (hb : S.Bounded p h q) :
    eventProb (S.replay x p t log ts) (S.newAt t) ≤
      ∑ i : Fin (h + 1), winProb ((S.pick x p t log ts i.val).bind (S.test x)) := by
  induction p generalizing t log ts h q with
  | submit m σ =>
    rw [Fin.sum_univ_succ]
    apply le_add_right
    simp only [replay, pick, PMF.pure_bind, test, eventProb_bind_eq, win_bind]
    cases ht : t.lookup (σ.1, m) with
    | some c =>
      rw [known t _ _ ht]
      change mean (PMF.pure _) _ ≤ _
      rw [mean_pure, eventProb_pure]
      by_cases hm : m ∈ log <;> cases hc : S.check x σ.1 c σ.2 <;>
        simp [finish, hm, hc, newAt, ht]
    | none =>
      rw [fresh t _ ht]
      change mean (PMF.map ..) _ ≤ _
      change mean ((uniform S.Challenge).bind _) _ ≤ _
      rw [mean_bind]
      apply mean_mono
      intro c
      simp only [Function.comp_apply, mean_pure]
      by_cases hm : m ∈ log <;> cases hc : S.check x σ.1 c σ.2 <;>
        simp [finish, hm, hc, newAt, eventProb_pure, ht]
  | draw μ k ih =>
    simp only [replay, pick, PMF.bind_bind, win_bind, eventProb_bind_eq]
    rw [← mean_sum]
    apply mean_mono
    intro y
    simpa only [win_bind] using ih y t log ts h q (hb y)
  | sign m k ih =>
    rw [Bounded] at hb
    cases ts with
    | nil => simp [replay, eventProb_pure, newAt]
    | cons a ts =>
      simp only [replay, pick]
      split
      · exact (S.signed x _ t log ts (a.1, m) a.2.1).trans
          (ih _ _ _ _ h (q - 1) (hb.2 _))
      · simp [eventProb_pure, newAt]
  | hash i k ih =>
    rw [Bounded] at hb
    cases h with
    | zero => omega
    | succ h =>
      rw [Fin.sum_univ_succ]
      simp only [replay, Fin.val_succ, Fin.val_zero, pick, PMF.pure_bind, test, PMF.bind_bind]
      cases ht : t.lookup i with
      | some c =>
        simp only [known t i c ht, PMF.pure_bind]
        exact le_add_left (ih c t log ts h q (hb.2 _))
      | none =>
        simp only [fresh t i ht, PMF.bind_map, Function.comp_def, eventProb_bind_eq, win_bind]
        rw [← mean_sum, ← mean_add]
        apply mean_mono
        intro c
        simpa only [win_bind] using (S.branch x (k c) t log ts i c).trans
          (add_le_add le_rfl (ih c ((i, c) :: t) log ts h q (hb.2 _)))

end
end FiatShamir.Sigma
