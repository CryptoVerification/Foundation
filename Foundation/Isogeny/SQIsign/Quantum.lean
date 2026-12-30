module

public import Foundation.Isogeny.SQIsign.Adaptive
public import Foundation.Isogeny.SQIsign.Variation

/-!
# SQIsign identification with conditional hints and no secret signing key

The public signer is an ideal sampling oracle, with no efficiency claim.
Its conditional hint distribution depends on the fixed hash function.
-/

@[expose] public section

namespace SQIsign.Geometry

open QROM FiatShamir Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {S : Suite} {M W : Type} (G : Geometry S)
    (body : S.Key → G.Hint → PMF S.Body) (μ : PMF S.Curve)

/-- Draw the commitment before reading the challenge. No hash resampling. -/
def publicSign (x : S.Key) (H : S.Curve × M → S.Challenge) (m : M) :=
  μ.bind fun b => G.reply body x b (H (b,m))

variable {G body μ} {ε : ℝ≥0∞} (C : G.Correspondence body μ ε)
include C in
theorem Correspondence.sign (k : S.Key × S.Secret) (hk : k ∈ S.keygen.support)
    (H : S.Curve × M → S.Challenge) (m : M) :
    Loss ((S.sign k.1 k.2 m).run H) (G.publicSign body μ k.1 H m) ε := by
  intro f a bound
  simp only [Suite.sign, Query.run, C.law k hk, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, publicSign]
  rw [mean_bind, mean_bind]
  apply mean_le_loss
  intro b hb
  have h := (C.response k hk b hb (H (b,m))).loss.1 f a bound
  exact h

variable [Fintype S.Curve] [Fintype M] [Fintype W]

/-- Identification success averaged over the public key marginal. -/
def publicWin (G : Geometry S) (body : S.Key → G.Hint → PMF S.Body) (μ : PMF S.Curve)
    (idle : S.Register M W) (A : S.Key → S.Quantum M W) (q : Nat) :=
  mean (S.keygen.map Prod.fst) fun x => (A x).identify (G.publicSign body μ x)
    (S.opening x) q (ket idle)

/-- Switch the signer before the quadratic reduction so the statistical
error only carries the number of classical signing requests. -/
theorem comparison (G : Geometry S) (body : S.Key → G.Hint → PMF S.Body)
    (μ : PMF S.Curve)
    (close : ∀ k ∈ S.keygen.support, ∀ (H : S.Curve × M → S.Challenge) m,
      Loss ((S.sign k.1 k.2 m).run H) (G.publicSign body μ k.1 H m) ε)
    (idle : S.Register M W) (A : S.Key → S.Quantum M W)
    (q s : Nat) (hashes : ∀ x, (A x).Queries q) (signs : ∀ x, (A x).Signatures s) :
    S.quantumWin idle A ≤ ((2 * q + 1) ^ 2 : Nat) * G.publicWin body μ idle A q + s * ε := by
  unfold Suite.quantumWin publicWin
  simp only [PMF.map, mean_bind, mean_pure, Function.comp_apply]
  rw [QROM.scale]
  apply mean_le_loss
  intro k hk
  have red := QROM.Program.reduction (G.publicSign body μ k.1) (S.opening k.1) Prod.snd
    (S.verdict k.1) (S.opening_sum k.1) (S.opening_message k.1) (by
      intro H H' i same m ne
      have e (b : S.Curve) : H (b,m) = H' (b,m) :=
        same _ fun h => ne (congrArg Prod.snd h)
      simp only [publicSign, e]) (A k.1) q (hashes k.1) (ket idle)
  have equal : mean (uniform (S.Curve × M → S.Challenge)) (fun H =>
      QROM.Program.score H (G.publicSign body μ k.1 H) (S.verdict k.1 H) (A k.1) [] (ket idle)) ≤
      (((2 * q + 1) ^ 2 : Nat) : ℝ≥0∞) * (A k.1).identify (G.publicSign body μ k.1)
        (S.opening k.1) q (ket idle) := by
    refine le_trans ?_ red
    apply le_of_eq
    apply congrArg (fun ν => mean ν (fun H => QROM.Program.score H
      (G.publicSign body μ k.1 H) (S.verdict k.1 H) (A k.1) [] (ket idle)))
    exact congrArg (fun t => @uniform (S.Curve × M → S.Challenge) t _) (Subsingleton.elim _ _)
  refine le_trans ?_ (add_le_add equal le_rfl)
  apply mean_le_loss
  intro H _
  have step := QROM.Program.replace_signer H _ _ (S.verdict k.1 H) (close k hk H)
    (A k.1) s (signs k.1) [] (ket idle)
  rwa [mass_ket, one_mul] at step

include C in
/-- At the actual commitment marginal only response discrepancies enter. -/
theorem Correspondence.quantum (idle : S.Register M W) (A : S.Key → S.Quantum M W)
    (q s : Nat) (hashes : ∀ x, (A x).Queries q) (signs : ∀ x, (A x).Signatures s) :
    S.quantumWin idle A ≤ ((2 * q + 1) ^ 2 : Nat) * G.publicWin body μ idle A q + s * ε := by
  exact G.comparison body μ C.sign idle A q s hashes signs

include C in
/-- Switch to stationary commitments before the identification reduction.
The cost of mixing is linear in the number of classical signing calls. -/
theorem Correspondence.stationary {δ : ℝ≥0∞} (mix : Close μ G.stationary δ)
    (idle : S.Register M W) (A : S.Key → S.Quantum M W)
    (q s : Nat) (hashes : ∀ x, (A x).Queries q) (signs : ∀ x, (A x).Signatures s) :
    S.quantumWin idle A ≤ ((2 * q + 1) ^ 2 : Nat) *
      G.publicWin body G.stationary idle A q + s * (ε + δ) := by
  refine G.comparison body G.stationary ?_ idle A q s hashes signs
  intro k hk H m
  exact (C.sign k hk H m).trans (mix.loss.bind (fun b => G.reply body k.1 b (H (b,m))))

/-- Two explicit asymptotic assumptions for a family of finite programs.
Resource restrictions on gates remain a separate choice of family. -/
theorem public_secure {T : Nat → Suite} {Msg Work : Nat → Type}
    [∀ n, Fintype (T n).Curve] [∀ n, Fintype (Msg n)] [∀ n, Fintype (Work n)]
    {geom : ∀ n, Geometry (T n)} {pack : ∀ n, (T n).Key → (geom n).Hint → PMF (T n).Body}
    {law : ∀ n, PMF (T n).Curve} {error : Nat → ℝ≥0∞}
    (matchLaw : ∀ n, (geom n).Correspondence (pack n) (law n) (error n))
    (A : QuantumFamily T Msg Work) (s : Nat → Nat) (poly : PolynomiallyBounded s)
    (bounded : ∀ n x, (A.attack n x).Signatures (s n)) (near : Negligible error)
    (identification : Negligible (fun n =>
      (geom n).publicWin (pack n) (law n) (A.idle n) (A.attack n) (A.queries n))) :
    Negligible (fun n => (T n).quantumWin (A.idle n) (A.attack n)) := by
  have loss := (((PolynomiallyBounded.const 2).mul A.polynomial).add (.const 1)).pow 2
  exact Negligible.mono (fun n => (matchLaw n).quantum (A.idle n) (A.attack n)
    (A.queries n) (s n) (A.bounded n) (bounded n))
      ((identification.mul_polynomial loss).add (near.mul_polynomial poly))

end
end SQIsign.Geometry
