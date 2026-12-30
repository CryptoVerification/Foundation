module

public import Foundation.SQIsign.Protocol

/-!
# EUF-CMA for the transmitted SQIsign signature

For one public key, the oracle domain represents the corresponding section of
HASH(pk, Ecom, msg). A failed reconstruction rejects before the final query.
-/

@[expose] public section

namespace SQIsign.Suite

open FiatShamir Foundation.Probability
open scoped Classical
noncomputable section

variable (S : Suite) {M : Type}

/-- An adversary sees only compressed signatures. -/
inductive Attack (M : Type) : Type 1 where
  /-- Submit a message and the transmitted fields. -/
  | submit (m : M) (σ : S.Signature)
  /-- Ask for a hash at this public key. -/
  | hash (i : S.Curve × M) (k : S.Challenge → Attack M)
  /-- Obtain a compressed signature. -/
  | sign (m : M) (k : S.Signature → Attack M)
  /-- Private randomness. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → Attack M)

/-- Algorithm 3.23 with ideal randomness supplied by the backend. -/
def sign (x : S.Key) (w : S.Secret) (m : M) :
    Query (S.Curve × M) S.Challenge S.Signature :=
  .draw (S.commit x w) fun a => .ask (a.1, m) fun c =>
    .draw (S.respond a.2 c) fun r => .done (S.pack c r)

/-- Algorithm 3.24 on typed inputs. -/
def verify (x : S.Key) (m : M) (σ : S.Signature) :
    Query (S.Curve × M) S.Challenge Bool :=
  match S.recover x σ with
  | none => .done false
  | some a => .ask (a, m) fun c => .done (decide (σ.1 = c))

/-- The local arithmetic identity required for honest correctness. -/
def Correct : Prop :=
  ∀ k ∈ S.keygen.support, ∀ a ∈ (S.commit k.1 k.2).support, ∀ c,
    ∀ r ∈ (S.respond a.2 c).support, S.kani (S.quotient k.1 c) (S.pack c r).2 = some a.1

/-- Honest signatures verify under every fixed hash if recovery succeeds. -/
theorem sign_correct (hc : S.Correct) (k : S.Key × S.Secret) (hk : k ∈ S.keygen.support)
    (m : M) (hash : S.Curve × M → S.Challenge) :
    ((S.sign k.1 k.2 m >>= S.verify k.1 m).run hash) = PMF.pure true := by
  rw [Query.run_bind]
  simp only [sign, Query.run, PMF.bind_bind, PMF.pure_bind]
  have aux {Y : Type} (μ : PMF Y) (f : Y → PMF Bool)
      (h : ∀ y ∈ μ.support, f y = PMF.pure true) : μ.bind f = PMF.pure true :=
    (bind_congr_of_support μ f (fun _ => PMF.pure true) h).trans (PMF.bind_const _ _)
  apply aux
  intro a ha
  apply aux
  intro r hr
  rw [verify, recover_pack, hc k hk a ha _ r hr]
  simp [Query.run, pack]

/-- The challenger owns the log of signed messages and shares the hash table. -/
def play (x : S.Key) (w : S.Secret) :
    S.Attack M → List M → Query (S.Curve × M) S.Challenge Bool
  | .submit m σ, log => if m ∈ log then .done false else S.verify x m σ
  | .draw μ k, log => .draw μ fun y => play x w (k y) log
  | .hash i k, log => .ask i fun c => play x w (k c) log
  | .sign m k, log => (S.sign x w m).bind fun σ => play x w (k σ) (m :: log)

/-- EUF-CMA with one key and a persistent random oracle. -/
def game (A : S.Key → S.Attack M) : PMF Bool :=
  S.keygen.bind fun k => ROM.run (S.play k.1 k.2 (A k.1) []) []

/-- Expand only the final candidate. On failure the dummy commitment is
irrelevant because the general checker also requires successful recovery. -/
def expand (x : S.Key) : S.Attack M → S.protocol.Forger M
  | .submit m σ => .submit m ((S.recover x σ).getD x.1, σ)
  | .draw μ k => .draw μ fun y => expand x (k y)
  | .hash i k => .hash i fun c => expand x (k c)
  | .sign m k => .sign m fun σ => expand x (k σ.2)

/-- Simulation is exact at every intermediate log and table. -/
theorem play_eq (x : S.Key) (w : S.Secret) (p : S.Attack M) (log : List M)
    (t : S.protocol.Cache M) :
    ROM.run (S.play x w p log) t =
      ROM.run (S.protocol.play x w (S.expand x p) log) t := by
  induction p generalizing log t with
  | draw μ k ih =>
    simp only [play, expand, FiatShamir.Sigma.play, ROM.run]
    exact congrArg (PMF.bind μ) (funext fun y => ih y log t)
  | hash i k ih =>
    simp only [play, expand, FiatShamir.Sigma.play, ROM.run]
    exact congrArg (PMF.bind _) (funext fun z => ih z.2 log z.1)
  | sign m k ih =>
    simp only [play, expand, FiatShamir.Sigma.play, sign, FiatShamir.Sigma.sign,
      Query.bind, ROM.run]
    apply congrArg (PMF.bind (S.commit x w))
    funext a
    apply congrArg (PMF.bind _)
    funext z
    change _ = ((S.respond a.2 z.2).map (S.pack z.2)).bind _
    erw [PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun r => ih (S.pack z.2 r) _ _)
  | submit m σ =>
    by_cases hm : m ∈ log
    · simp [play, expand, FiatShamir.Sigma.play, hm, ROM.run]
    simp only [play, expand, FiatShamir.Sigma.play, hm, ↓reduceIte, verify,
      FiatShamir.Sigma.verify]
    cases he : S.recover x σ with
    | none => simp [ROM.run, protocol, he, PMF.bind_const]
    | some a =>
      simp only [Option.getD_some, ROM.run]
      apply congrArg (PMF.bind _)
      funext z
      simp [protocol, he]

/-- Transfer the full experiment, with no encoding loss or extra signature requests. -/
theorem game_eq (A : S.Key → S.Attack M) :
    S.game A = S.protocol.game (fun x => S.expand x (A x)) :=
  congrArg (PMF.bind S.keygen) (funext fun k => S.play_eq k.1 k.2 (A k.1) [] [])

end
end SQIsign.Suite
