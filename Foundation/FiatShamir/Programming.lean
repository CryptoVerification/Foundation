module

public import Foundation.FiatShamir.Simulation

/-!
# Cost of programming the random oracle at signing requests
-/

@[expose] public section

namespace FiatShamir.Sigma

open CryptoOracle.RandomOracle Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable (S : Sigma) {M : Type} {δ : ℝ≥0∞}

/-- A cache hit requires guessing one of the previously recorded commitments. -/
theorem hit_le (spread : S.Spread δ) (key : S.Statement × S.Witness)
    (hk : key ∈ S.generate.support) (t : S.Cache M) (m : M) :
    eventProb (S.commit key.1 key.2) (fun a => t.lookup (a.1, m) ≠ none) ≤
      t.length * δ := by
  induction t with
  | nil => simp
  | cons z t ih =>
    refine (eventProb_mono _ (other := fun a => a.1 = z.1.1 ∨ t.lookup (a.1, m) ≠ none)
      ?_).trans ((eventProb_or_le _ _ _).trans ?_)
    · intro a ha
      by_cases he : (a.1, m) = z.1
      · exact Or.inl (congrArg Prod.fst he)
      · right
        simpa [List.lookup_cons, he] using ha
    · simpa [add_mul, add_comm] using add_le_add (spread key hk z.1.1) ih

private theorem loss {Y : Type} (μ : PMF Y) (bad : Y → Prop)
    (f : Y → PMF Bool) (g : Y → PMF (S.Result M)) (a b : ℝ≥0∞)
    (hb : eventProb μ bad ≤ b)
    (h : ∀ y, ¬bad y → winProb (f y) ≤ eventProb (g y) (·.isSome = true) + a) :
    winProb (μ.bind f) ≤ eventProb (μ.bind g) (·.isSome = true) + (a + b) := by
  rw [win_bind, eventProb_bind_eq]
  change _ ≤ mean μ (fun y => eventProb (g y) (·.isSome = true)) + (a + b)
  have aux : ∀ y, winProb (f y) ≤
      eventProb (g y) (·.isSome = true) + (a + (if bad y then 1 else 0)) := by
    intro y
    split
    · exact (eventProb_le_one _ _).trans (le_add_self.trans le_add_self)
    next hy => simpa using h y hy
  apply (mean_mono μ aux).trans
  rw [mean_add, mean_add, mean_const, mean_indicator]
  exact add_le_add le_rfl (add_le_add le_rfl hb)

private theorem grow (t : S.Cache M) (i : S.Address M) (z : S.Cache M × S.Challenge)
    (hz : z ∈ (oracle t i).support) : z.1.length ≤ t.length + 1 := by
  cases ht : t.lookup i with
  | none =>
    rw [fresh t i ht, PMF.mem_support_map_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp
  | some c =>
    rw [known t i c ht, PMF.mem_support_pure_iff] at hz
    simp [hz]

/-- A batch of honest transcripts can answer adaptive signing requests.
Each attempted signature costs at most the cache capacity times the point mass. -/
theorem programming (spread : S.Spread δ) (key : S.Statement × S.Witness)
    (hk : key ∈ S.generate.support) (p : S.Forger M) (t : S.Cache M) (log : List M)
    (h q cap : Nat) (bounds : S.Bounded p h q) (size : t.length + h + q ≤ cap) :
    winProb (ROM.run (S.play key.1 key.2 p log) t) ≤
      eventProb ((copies (S.honest key.1 key.2) q).bind (S.replay key.1 p t log))
        (·.isSome = true) + q * (cap * δ) := by
  induction p generalizing t log h q with
  | submit m σ =>
    simp only [play, replay, PMF.bind_const]
    by_cases hm : m ∈ log
    · simp [hm, ROM.run]
    simp only [hm, ↓reduceIte, verify, ROM.run, win_bind, eventProb_bind_eq]
    apply le_add_right
    apply ENNReal.tsum_le_tsum
    intro z
    apply mul_le_mul_right
    simp [finish, hm, winProb, eventProb_pure]
    split <;> simp_all
  | draw μ k ih =>
    simp only [play, ROM.run, replay]
    rw [PMF.bind_comm (copies ..), win_bind, eventProb_bind_eq]
    apply mean_le_loss
    exact fun y _ => ih y t log h q (bounds y) size
  | hash i k ih =>
    rw [Bounded] at bounds
    simp only [play, ROM.run, replay]
    rw [PMF.bind_comm (copies ..), win_bind, eventProb_bind_eq]
    apply mean_le_loss
    intro z hz
    have := S.grow t i z hz
    exact ih z.2 z.1 log (h - 1) q (bounds.2 _) (by omega)
  | sign m k ih =>
    rw [Bounded] at bounds
    cases q with
    | zero => omega
    | succ q =>
      simp only [play, sign, Query.bind, ROM.run, copies, honest, PMF.bind_bind,
        PMF.pure_bind, replay, Nat.cast_succ, add_mul, one_mul]
      apply S.loss _ (fun a => t.lookup (a.1, m) ≠ none)
      · exact (S.hit_le spread key hk t m).trans
          (mul_le_mul_left (Nat.cast_le.mpr (by omega)) _)
      intro a ha
      have ht := not_ne_iff.mp ha
      simp only [fresh t _ ht, PMF.bind_map, Function.comp_def, ht, ↓reduceIte,
        win_bind, eventProb_bind_eq]
      apply mean_le_loss
      intro c _
      apply mean_le_loss
      intro r _
      simpa only [eventProb_bind_eq, honest] using
        ih (a.1, r) (((a.1, m), c) :: t) (m :: log) h q (bounds.2 _)
          (by simp only [List.length_cons]; omega)

end
end FiatShamir.Sigma
