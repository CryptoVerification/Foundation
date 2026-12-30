module

public import Foundation.Isogeny.SeaSign.Replay

/-!
# Programming one SeaSign request

Earlier assignments and later queries are charged separately. On a rejection
we compare the actual continuation to the same code with the hash update
erased. The expected number of visits is bounded without conditioning the
nonce distribution on either accepting or rejecting.
-/

@[expose] public section

namespace SeaSign.Suite

open Foundation.Probability FiatShamir CryptoOracle.RandomOracle
open scoped Classical ENNReal FiatShamir.Sigma
noncomputable section

variable (P : Suite) {M : Type} {δ : ℝ≥0∞}

/-- A point mass bound for the wide nonce box, before any rejection. -/
def Spread (δ : ℝ≥0∞) : Prop :=
  ∀ u, eventProb (uniform P.Nonce) (fun f => P.ephemeral f = u) ≤ δ

theorem protocol_spread (spread : P.Spread δ) : P.protocol.Spread δ := by
  intro k _ u
  change eventProb (P.commit k.2) _ ≤ δ
  unfold commit
  erw [eventProb_map]
  exact spread u

/-- Address touched by one signing trial. -/
def address (m : M) (f : P.Nonce) : P.protocol.Address M := (P.ephemeral f, m)

/-- The exceptional mass includes both the previous assignments and the
visits made by the continuation that received failure. -/
def cost (m : M) (p : Query (P.protocol.Address M) P.protocol.Challenge Bool)
    (t : P.protocol.Cache M) (f : P.Nonce) : ℝ≥0∞ :=
  (if t.lookup (P.address m f) ≠ none then 1 else 0) + visits p t (P.address m f)

theorem cost_le (spread : P.Spread δ) (a : P.Secret) (m : M)
    (p : Query (P.protocol.Address M) P.protocol.Challenge Bool)
    (t : P.protocol.Cache M) (n cap : Nat) (b : p.Bounded n) (size : t.length + n ≤ cap) :
    mean (uniform P.Nonce) (P.cost m p t) ≤ cap * δ := by
  have hk : (P.publish a, a) ∈ P.protocol.generate.support :=
    (PMF.mem_support_map_iff ..).mpr ⟨a, PMF.mem_support_uniformOfFintype a, rfl⟩
  have old := P.protocol.hit_le (P.protocol_spread spread) _ hk t m
  change eventProb (P.commit a) _ ≤ _ at old
  unfold commit at old
  erw [eventProb_map] at old
  have light (i : P.protocol.Address M) :
      eventProb (uniform P.Nonce) (fun f => P.address m f = i) ≤ δ :=
    (eventProb_mono _ (fun _ h => congrArg Prod.fst h)).trans (spread i.1)
  unfold cost
  have flag : (mean (uniform P.Nonce) fun f =>
      if t.lookup (P.address m f) ≠ none then 1 else 0) =
      eventProb (uniform P.Nonce) (fun f => t.lookup (P.address m f) ≠ none) := by
    rw [← mean_indicator]
    apply congrArg (mean _)
    funext f
    split_ifs <;> rfl
  rw [mean_add, flag]
  refine (add_le_add old (visits_le _ _ light p t n b)).trans ?_
  rw [← add_mul, ← Nat.cast_add]
  exact mul_le_mul_left (Nat.cast_le.mpr size) _

/-- Induction invariant after a single visible signing outcome. -/
def Next (a : P.Secret) (m : M) (k : Option P.Signature → P.Attack M)
    (t : P.protocol.Cache M) (log : List M) (b : Nat) (ε : ℝ≥0∞) : Prop :=
  (winProb (ROM.run (P.play a (k none) log) t) ≤
    P.replay (P.publish a) (k none) t log (b + 1) + ε) ∧
  ∀ (σ : P.Signature) (i : P.protocol.Address M) (c : P.Challenge),
    winProb (ROM.run (P.play a (k (some σ)) (m :: log)) ((i, c) :: t)) ≤
      P.replay (P.publish a) (k (some σ)) ((i, c) :: t) (m :: log) b + ε

private theorem fresh_attempt (a : P.Secret) (m : M)
    (k : Option P.Signature → P.Attack M) (t : P.protocol.Cache M)
    (log : List M) (b : Nat) (ε : ℝ≥0∞) (next : P.Next a m k t log b ε)
    (f : P.Nonce) (c : P.protocol.Challenge) (new : t.lookup (P.address m f) = none) :
    let σ := P.respond a f c
    winProb (ROM.run (P.play a (k σ) (if σ.isSome then m :: log else log))
      ((P.address m f, c) :: t)) ≤
      P.resume (P.publish a) m k t log b (P.visible a c f) +
        (ε + P.cost m (P.play a (k none) log) t f) := by
  dsimp only [visible]
  cases e : P.respond a f c with
  | none =>
    have drop := erase (P.play a (k none) log) t ((P.address m f, c) :: t) (P.address m f)
      (fun l h => by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h])
    unfold cost
    rw [if_neg (not_not.mpr new), zero_add, ← add_assoc]
    exact drop.trans (add_le_add next.1 le_rfl)
  | some σ =>
    simp only [Option.map_some, resume, Bank.accepted, Option.isSome_some, ↓reduceIte]
    erw [if_pos new]
    exact (next.2 σ (P.address m f) c).trans (add_le_add le_rfl le_self_add)

theorem attempt (a : P.Secret) (m : M) (k : Option P.Signature → P.Attack M)
    (t : P.protocol.Cache M) (log : List M) (b : Nat) (ε : ℝ≥0∞)
    (next : P.Next a m k t log b ε) (spread : P.Spread δ)
    (n cap : Nat) (bound : (P.play a (k none) log).Bounded n) (size : t.length + n ≤ cap) :
    winProb (ROM.run (P.play a (.sign m k) log) t) ≤
      P.replay (P.publish a) (.sign m k) t log (b + 1) + (ε + cap * δ) := by
  rw [P.replay_sign]
  simp only [play, sign, Query.bind, ROM.run, win_bind]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl
    (P.cost_le spread a m _ t n cap bound size)))
  rw [← mean_const (uniform P.Nonce) ε, ← mean_add, ← mean_add]
  apply mean_mono
  intro f
  by_cases old : t.lookup (P.address m f) ≠ none
  · unfold cost
    rw [if_pos old]
    apply le_trans (b := 1)
    · refine le_trans ?_ (mean_const (oracle t (P.address m f)) 1).le
      apply mean_mono; intro z; exact eventProb_le_one _ _
    exact le_self_add.trans (le_add_self.trans le_add_self)
  have new := not_ne_iff.mp old
  erw [fresh t (P.address m f) new]
  simp only [PMF.map, mean_bind, Function.comp_def, mean_pure]
  apply mean_le_loss
  intro c _
  exact P.fresh_attempt a m k t log b ε next f c new

end
end SeaSign.Suite
