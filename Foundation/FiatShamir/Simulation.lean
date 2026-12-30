module

public import Foundation.FiatShamir.Game
public import Foundation.FiatShamir.Expectation

/-!
# Programming signing requests from a passive transcript batch

Abort on a previously assigned address. An accepted candidate carries its
address so a later reduction can select a particular hash query.
-/

@[expose] public section

namespace FiatShamir.Sigma

open CryptoOracle.RandomOracle Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable (S : Sigma) {M : Type}

/-- Use the same equality test as the generic oracle implementation. -/
scoped instance (priority := high) addressBEq : BEq (S.Address M) := instBEqOfDecidableEq

/-- Private table of assignments for one key. -/
abbrev Cache (M : Type) := Table (S.Address M) S.Challenge

/-- An accepted message and signature or rejection. -/
abbrev Result (M : Type) := Option (S.Address M × S.Response)

/-- Finish the simulation with a public verification query. -/
def finish (x : S.Statement) (m : M) (σ : S.Signature) (log : List M) (c : S.Challenge) :
    S.Result M :=
  if m ∈ log then none
  else if S.check x σ.1 c σ.2 then some ((σ.1, m), σ.2) else none

/-- Offline signing simulation. The forger never receives the transcript bank. -/
def replay (x : S.Statement) :
    S.Forger M → S.Cache M → List M → List S.Transcript → PMF (S.Result M)
  | .submit m σ, t, log, _ =>
    (oracle t (σ.1, m)).bind fun z => PMF.pure (S.finish x m σ log z.2)
  | .draw μ k, t, log, ts => μ.bind fun y => replay x (k y) t log ts
  | .hash i k, t, log, ts =>
    (oracle t i).bind fun z => replay x (k z.2) z.1 log ts
  | .sign _ _, _, _, [] => PMF.pure none
  | .sign m k, t, log, (a, c, r) :: ts =>
    if t.lookup (a, m) = none then replay x (k (a, r)) (((a, m), c) :: t) (m :: log) ts
    else PMF.pure none

/-- Existing assignments survive any new oracle query. -/
theorem preserves (t : S.Cache M) (i : S.Address M) (z : S.Cache M × S.Challenge)
    (hz : z ∈ (oracle t i).support) :
    z.1.lookup i = some z.2 ∧
    ∀ j c, t.lookup j = some c → z.1.lookup j = some c := by
  cases h : t.lookup i with
  | some c =>
    rw [known t i c h, PMF.mem_support_pure_iff] at hz
    subst z
    exact ⟨h, fun _ _ e => e⟩
  | none =>
    rw [fresh t i h, PMF.mem_support_map_iff] at hz
    obtain ⟨c, _, rfl⟩ := hz
    refine ⟨by simp, ?_⟩
    intro j d hd
    have ne : j ≠ i := by rintro rfl; simp [h] at hd
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, hd]

/-- Replay only returns fresh messages and respects all previously fixed challenges. -/
theorem replay_valid (x : S.Statement) (p : S.Forger M) (t : S.Cache M)
    (log : List M) (ts : List S.Transcript) (i : S.Address M) (r : S.Response)
    (h : some (i, r) ∈ (S.replay x p t log ts).support) :
    i.2 ∉ log ∧ ∀ c, t.lookup i = some c → S.check x i.1 c r = true := by
  induction p generalizing t log ts with
  | submit m σ =>
    rw [replay, PMF.mem_support_bind_iff] at h
    obtain ⟨z, hz, he⟩ := h
    rw [PMF.mem_support_pure_iff, finish] at he
    split at he
    · contradiction
    next hm =>
      split at he
      next hv =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        refine ⟨hm, fun c hc => ?_⟩
        obtain ⟨ht, keep⟩ := S.preserves t _ z hz
        have eq := Option.some.inj (ht.symm.trans (keep _ _ hc))
        exact eq ▸ hv
      · contradiction
  | draw μ k ih =>
    rw [replay, PMF.mem_support_bind_iff] at h
    obtain ⟨y, _, hy⟩ := h
    exact ih y _ _ _ hy
  | hash j k ih =>
    rw [replay, PMF.mem_support_bind_iff] at h
    obtain ⟨z, hz, hy⟩ := h
    obtain ⟨hl, hv⟩ := ih z.2 _ _ _ hy
    exact ⟨hl, fun c hc => hv c ((S.preserves t j z hz).2 i c hc)⟩
  | sign m k ih =>
    cases ts with
    | nil => simp [replay] at h
    | cons a ts =>
      rw [replay] at h
      split at h
      · obtain ⟨hl, hv⟩ := ih _ _ _ _ h
        simp only [List.mem_cons, not_or] at hl
        have ne : i ≠ (a.1, m) := fun e => hl.1 (congrArg Prod.snd e)
        exact ⟨hl.2, fun c hc => hv c (by
          simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, hc])⟩
      · simp at h

end
end FiatShamir.Sigma
