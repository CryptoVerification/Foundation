module

public import Foundation.Isogeny.SeaSign.Game
public import Foundation.Isogeny.SeaSign.Erasure

/-!
# Replaying only the accepted transcripts

The ideal interaction receives a bank of independently simulated *successful*
transcripts. On failure the bank and oracle table do not change.
-/

@[expose] public section

namespace SeaSign

open Foundation.Probability FiatShamir CryptoOracle.RandomOracle
open scoped Classical ENNReal FiatShamir.Sigma
noncomputable section

variable {M : Type}

namespace Bank

variable (S : FiatShamir.Sigma) (x : S.Statement) (μ : PMF S.Transcript)

/-- Success in the simulation from b fresh transcripts. -/
def win (p : S.Forger M) (t : S.Cache M) (log : List M) (b : Nat) : ℝ≥0∞ :=
  eventProb ((FiatShamir.Sigma.copies μ b).bind (S.replay x p t log)) (·.isSome = true)

theorem draw {X : Type} (ν : PMF X) (k : X → S.Forger M) (t : S.Cache M)
    (log : List M) (b : Nat) :
    win S x μ (.draw ν k) t log b = mean ν (fun y => win S x μ (k y) t log b) := by
  simp only [win, FiatShamir.Sigma.replay]
  rw [PMF.bind_comm, eventProb_bind_eq]
  rfl

theorem hash (i : S.Address M) (k : S.Challenge → S.Forger M) (t : S.Cache M)
    (log : List M) (b : Nat) :
    win S x μ (.hash i k) t log b =
      mean (oracle t i) (fun z => win S x μ (k z.2) z.1 log b) := by
  simp only [win, FiatShamir.Sigma.replay]
  rw [PMF.bind_comm, eventProb_bind_eq]
  rfl

/-- Program a successful transcript only at an unassigned address. -/
def accepted (m : M) (k : S.Response → S.Forger M) (t : S.Cache M)
    (log : List M) (b : Nat) (z : S.Transcript) : ℝ≥0∞ :=
  if t.lookup (z.1, m) = none then
    win S x μ (k z.2.2) (((z.1, m), z.2.1) :: t) (m :: log) b
  else 0

theorem sign (m : M) (k : S.Response → S.Forger M) (t : S.Cache M)
    (log : List M) (b : Nat) :
    win S x μ (.sign m (fun σ => k σ.2)) t log (b + 1) =
      mean μ (accepted S x μ m k t log b) := by
  simp only [win, FiatShamir.Sigma.copies, PMF.bind_bind, PMF.pure_bind,
    FiatShamir.Sigma.replay]
  rw [eventProb_bind_eq]
  change mean μ _ = _
  apply congrArg (mean μ)
  funext z
  unfold accepted
  split
  · rfl
  · simp [PMF.bind_const, eventProb_pure]

end Bank

namespace Suite

variable (P : Suite)

/-- The simulated probability on a SeaSign adversary. -/
def replay (x : P.Curve) (p : P.Attack M) (t : P.protocol.Cache M) (log : List M)
    (b : Nat) := Bank.win P.protocol x (P.simulate x) (P.expand x p) t log b

/-- Branch on the publicly visible outcome. A failed attempt consumes no
transcript and has no effect on the simulated table. -/
def resume (x : P.Curve) (m : M) (k : Option P.Signature → P.Attack M)
    (t : P.protocol.Cache M) (log : List M) (b : Nat) : Option P.protocol.Transcript → ℝ≥0∞
  | none => P.replay x (k none) t log (b + 1)
  | some z => Bank.accepted P.protocol x (P.simulate x) m
    (fun r => P.expand x (k r)) t log b z

/-- The simulator's public coin and transcript bank have exactly the same
visible law as fresh nonces and fresh challenges, averaged jointly. -/
theorem replay_sign (a : P.Secret) (m : M) (k : Option P.Signature → P.Attack M)
    (t : P.protocol.Cache M) (log : List M) (b : Nat) :
    P.replay (P.publish a) (.sign m k) t log (b + 1) =
      mean (uniform P.Nonce) fun f => mean (uniform P.Challenge) fun c =>
        P.resume (P.publish a) m k t log b (P.visible a c f) := by
  let R := P.resume (P.publish a) m k t log b
  have e := congrArg (fun law => mean law R) (P.simulation a)
  simp only [PMF.map, mean_bind, Function.comp_def, mean_pure] at e
  refine Eq.trans ?_ e.symm
  erw [replay, expand, Bank.draw]
  apply congrArg (mean P.coin)
  funext yes
  cases yes with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, mean_pure]; rfl
  | true =>
    simp only [↓reduceIte, mean_bind, mean_pure]
    exact Bank.sign P.protocol (P.publish a) (P.simulate (P.publish a)) m
      (fun r => P.expand (P.publish a) (k r)) t log b

end Suite
end
end SeaSign
