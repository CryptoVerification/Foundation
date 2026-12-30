module

public import Foundation.SQIsign.Bounds
public import Foundation.QROM.Quadratic

/-!
# From conditional response laws to the transmitted signature

Keep the state conditional on the commitment. The comparison only sees
the packed response, so it is insensitive to simultaneous matrix negation.
-/

@[expose] public section

namespace SQIsign

open FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {X Y : Type} {ε : ℝ≥0∞}

/-- Joint sampling with a bounded probability of disagreement. -/
def Coupled (p q : PMF X) (ε : ℝ≥0∞) : Prop :=
  ∃ joint : PMF (X × X), joint.map Prod.fst = p ∧ joint.map Prod.snd = q ∧
    eventProb joint (fun z => z.1 ≠ z.2) ≤ ε

/-- A common scale is necessary on subnormalized quantum measurement branches. -/
def Loss (p q : PMF X) (ε : ℝ≥0∞) : Prop :=
  ∀ (f : X → ℝ≥0∞) (a : ℝ≥0∞), (∀ x, f x ≤ a) → mean p f ≤ mean q f + a * ε

theorem Coupled.loss {p q : PMF X} (h : Coupled p q ε) : Loss p q ε ∧ Loss q p ε := by
  obtain ⟨j, rfl, rfl, bad⟩ := h
  have aux (u v : X × X → X) (eq : ∀ x, u (x,x) = v (x,x)) : Loss (j.map u) (j.map v) ε := by
    intro f a bound
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_right bad a))
    rw [← mean_indicator, QROM.scale]
    simp only [PMF.map, mean_bind, Function.comp_apply, mean_pure, ← mean_add]
    apply mean_mono
    rintro ⟨x,y⟩
    by_cases e : x = y
    · subst y
      simp [eq]
    · simpa [e] using (bound (u (x,y))).trans (show a ≤ f (v (x,y)) + a from le_add_self)
  exact ⟨aux _ _ (fun _ => rfl), aux _ _ (fun _ => rfl)⟩

theorem Loss.mix (μ : PMF Y) {p q : Y → PMF X} (h : ∀ y, Loss (p y) (q y) ε) :
    Loss (μ.bind p) (μ.bind q) ε := by
  intro f a bound
  rw [mean_bind, mean_bind]
  exact mean_le_loss μ fun y _ => h y f a bound

theorem Loss.close {p q : PMF X} (h : Loss p q ε) (g : Loss q p ε) : Close p q ε := by
  intro D _
  change probabilityGap (winProb (p.bind D)) (winProb (q.bind D)) ≤ ε
  simp only [probabilityGap, win_bind, max_le_iff, tsub_le_iff_left]
  have b (x : X) : winProb (D x) ≤ 1 := eventProb_le_one _ _
  simpa only [one_mul] using And.intro (h _ 1 b) (g _ 1 b)

namespace Geometry

variable {S : Suite} (G : Geometry S)

/-- The public conditional sampler keeps the empty-response case of Figure 4. -/
def reply (body : S.Key → G.Hint → PMF S.Body) (x : S.Key) (b : S.Curve) (c : S.Challenge) :=
  (G.complete x c b).bind fun h => (body x h).map (S.pack c)

/-- Disintegrate private randomness before comparing distributions. -/
structure Correspondence (body : S.Key → G.Hint → PMF S.Body)
    (μ : PMF S.Curve) (ε : ℝ≥0∞) where
  /-- State conditional on the commitment, with an arbitrary version off support. -/
  state : S.Key → S.Secret → S.Curve → PMF S.State
  /-- Actual joint distribution, including the state used by Respond. -/
  law : ∀ k ∈ S.keygen.support, S.commit k.1 k.2 =
    μ.bind fun b => (state k.1 k.2 b).map (fun s => (b,s))
  /-- Only packed signatures are compared. -/
  response : ∀ k ∈ S.keygen.support, ∀ b ∈ μ.support, ∀ c,
    Coupled ((state k.1 k.2 b).bind fun s => (S.respond s c).map (S.pack c))
      (G.reply body k.1 b c) ε

theorem complete_fields (x : S.Key) (c : S.Challenge) (b : S.Curve) :
    ∀ h ∈ (G.complete x c b).support, h.1 = c ∧ h.2.1 = b := by
  unfold complete
  dsimp only
  split
  · intro h hh
    rw [PMF.mem_support_bindOnSupport_iff] at hh
    obtain ⟨_,_,hh⟩ := hh
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
    exact ⟨rfl,rfl⟩
  · simp

variable {G} {body : S.Key → G.Hint → PMF S.Body} {μ : PMF S.Curve}
    (C : G.Correspondence body μ ε)

theorem reply_eq (x : S.Key) (c : S.Challenge) (b : S.Curve) :
    (G.complete x c b).bind (G.simulator body x) =
      (G.reply body x b c).map (fun σ => (b,c,σ)) := by
  rw [reply, PMF.map_bind]
  apply bind_congr_of_support
  intro h hh
  obtain ⟨hc,hb⟩ := G.complete_fields x c b h hh
  simp [simulator, hc, hb, PMF.map_comp, Function.comp_def]
  rfl

include C

theorem Correspondence.marginal (k : S.Key × S.Secret) (hk : k ∈ S.keygen.support) :
    (S.commit k.1 k.2).map Prod.fst = μ := by
  simp [C.law k hk, Function.comp_def, PMF.map]

omit C in
private theorem average (ν : PMF Y) {p q : Y → PMF Bool}
    (h : ∀ y ∈ ν.support, probabilityGap (winProb (p y)) (winProb (q y)) ≤ ε) :
    probabilityGap (winProb (ν.bind p)) (winProb (ν.bind q)) ≤ ε := by
  simp only [probabilityGap, max_le_iff, tsub_le_iff_left] at h ⊢
  rw [win_bind, win_bind]
  exact ⟨mean_le_loss ν (fun y hy => (h y hy).1), mean_le_loss ν (fun y hy => (h y hy).2)⟩

/-- Change sampling order before exposing the packed signature. -/
theorem Correspondence.honest (k : S.Key × S.Secret) (hk : k ∈ S.keygen.support) :
    S.protocol.honest k.1 k.2 = (uniform S.Challenge).bind fun c => μ.bind fun b =>
      ((C.state k.1 k.2 b).bind fun s => (S.respond s c).map (S.pack c)).map
        (fun σ => (b,c,σ)) := by
  have eq : S.protocol.honest k.1 k.2 = (S.commit k.1 k.2).bind fun a =>
      (uniform S.Challenge).bind fun c =>
      ((S.respond a.2 c).map (S.pack c)).map (fun σ => (a.1,c,σ)) := rfl
  rw [eq, PMF.bind_comm (S.commit k.1 k.2), C.law k hk]
  simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
  rfl

omit C in
private theorem public_law (x : S.Key) :
    (G.hints μ x).bind (G.simulator body x) = (uniform S.Challenge).bind fun c =>
      μ.bind fun b => (G.reply body x b c).map (fun σ => (b,c,σ)) := by
  simp only [hints, PMF.bind_bind, reply_eq]
  rfl

theorem Correspondence.transcript (k : S.Key × S.Secret) (hk : k ∈ S.keygen.support) :
    Close (S.protocol.honest k.1 k.2) ((G.hints μ k.1).bind (G.simulator body k.1)) ε := by
  rw [C.honest k hk, public_law]
  change Close (X := S.Curve × S.Challenge × S.Signature) _ _ _
  intro D _
  simp only [observerGap, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply average
  intro c _
  apply average
  intro b hb
  have ⟨l,r⟩ := (C.response k hk b hb c).loss
  have e := l.close r (fun σ => D (b,c,σ)) trivial
  simp only [observerGap, PMF.bind_bind, PMF.bind_map, Function.comp_def] at e
  exact e

theorem Correspondence.privacy (q : Nat) (D : S.protocol.View → PMF Bool) :
    S.protocol.gap (G.hints μ) (G.simulator body) q D ≤ q * ε := by
  simp only [Sigma.gap, Sigma.real, Sigma.simulated, PMF.bind_bind, PMF.pure_bind]
  apply average
  intro k hk
  exact (C.transcript k hk).copies q (fun ts => D (k.1, ts)) trivial

/-- Version of the ROM bound with the privacy term derived from per-reply
couplings at the actual commitment law. -/
theorem Correspondence.bound {M : Type} (two : G.TwoOpenings)
    (A : S.Key → S.Attack M) (h q : Nat) {ρ δ η : ℝ≥0∞}
    (mass : ∀ a, eventProb G.stationary (· = a) ≤ ρ)
    (mixing : Close μ G.stationary δ)
    (budget : ∀ x, S.protocol.Bounded (S.expand x (A x)) h q)
    (oneEnd : S.protocol.relationAdv G.OneEnd G.hsim q
        (S.protocol.solver (G.sound two) (G.simulator body) (fun x => S.expand x (A x)) h) +
      ((2 ^ S.params.bits : Nat) : ℝ≥0∞)⁻¹ ≤ η ^ 2) :
    winProb (S.game A) ≤ ((h + 1 : Nat) : ℝ≥0∞) * (q * ε + q * δ + η) +
      q * (((h + q : Nat) : ℝ≥0∞) * (ρ + δ)) :=
  G.bound two body μ A h q C.marginal mass mixing budget (C.privacy q _) oneEnd

end Geometry
end
end SQIsign
