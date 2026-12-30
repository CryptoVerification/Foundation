module

public import Foundation.FiatShamir.Sigma
public import Foundation.FiatShamir.ROM
public import Foundation.Crypto.Semantics.Security.Asymptotic

/-!
# Fiat–Shamir signing and the classical ROM unforgeability game

The oracle input is the pair (commitment, message) for a single verification key.
Only the challenger supplies signing responses and keeps the signed-message log.
-/

@[expose] public section

namespace FiatShamir

open Foundation.Probability
open scoped Classical ENNReal
noncomputable section

namespace Sigma

variable (S : Sigma) (M : Type)

/-- The challenge is recomputed by verification. -/
abbrev Signature := S.Commitment × S.Response

/-- Domain separated fields, with no serialization ambiguity. -/
abbrev Address := S.Commitment × M

/-- Adaptive classical interaction. Private draws do not expose the oracle table. -/
inductive Forger : Type 1 where
  /-- Submit the final message and signature. -/
  | submit (m : M) (σ : S.Signature)
  /-- Query the public hash. -/
  | hash (i : S.Address M) (next : S.Challenge → Forger)
  /-- Request a signature, including on a previously signed message. -/
  | sign (m : M) (next : S.Signature → Forger)
  /-- Use private randomness. -/
  | draw {Y : Type} (law : PMF Y) (next : Y → Forger)

variable {M}

/-- Pathwise caps on adversarial hash and signing requests, respectively. -/
def Bounded : S.Forger M → Nat → Nat → Prop
  | .submit .., _, _ => True
  | .hash _ k, h, q => 0 < h ∧ ∀ c, Bounded (k c) (h - 1) q
  | .sign _ k, h, q => 0 < q ∧ ∀ σ, Bounded (k σ) h (q - 1)
  | .draw _ k, h, q => ∀ y, Bounded (k y) h q

/-- First move, hash, last move. -/
def sign (x : S.Statement) (w : S.Witness) (m : M) :
    Query (S.Address M) S.Challenge S.Signature :=
  .draw (S.commit x w) fun a => .ask (a.1, m) fun c =>
    .draw (S.respond a.2 c) fun r => .done (a.1, r)

/-- Verify against the same public hash function. -/
def verify (x : S.Statement) (m : M) (σ : S.Signature) :
    Query (S.Address M) S.Challenge Bool :=
  .ask (σ.1, m) fun c => .done (S.check x σ.1 c σ.2)

/-- Completeness implies signature correctness even for an arbitrary fixed hash. -/
theorem sign_correct (hc : S.Complete) (x : S.Statement) (w : S.Witness)
    (hw : S.relation x w) (m : M) (hash : S.Address M → S.Challenge) :
    ((S.sign x w m >>= S.verify x m).run hash) = PMF.pure true := by
  rw [Query.run_bind]
  simp only [sign, verify, Query.run, PMF.bind_bind, PMF.pure_bind]
  have aux {Y : Type} (μ : PMF Y) (f : Y → PMF Bool)
      (h : ∀ y ∈ μ.support, f y = PMF.pure true) : μ.bind f = PMF.pure true :=
    (bind_congr_of_support μ f (fun _ => PMF.pure true) h).trans (PMF.bind_const _ _)
  apply aux
  intro a ha
  apply aux
  intro r hr
  apply congrArg PMF.pure
  apply hc x w hw (a.1, hash (a.1, m), r)
  exact (PMF.mem_support_bind_iff ..).mpr ⟨a, ha, (PMF.mem_support_bind_iff ..).mpr
    ⟨_, PMF.mem_support_uniformOfFintype (hash (a.1, m)),
      (PMF.mem_support_bind_iff ..).mpr ⟨r, hr, by simp⟩⟩⟩

/-- Compile all participants into a single query tree with a private log. -/
def play (x : S.Statement) (w : S.Witness) :
    S.Forger M → List M → Query (S.Address M) S.Challenge Bool
  | .submit m σ, log => if m ∈ log then .done false else S.verify x m σ
  | .hash i k, log => .ask i fun c => play x w (k c) log
  | .sign m k, log => (S.sign x w m).bind fun σ => play x w (k σ) (m :: log)
  | .draw μ k, log => .draw μ fun y => play x w (k y) log

/-- Shared random oracle and a fresh key pair per experiment. -/
def game (A : S.Statement → S.Forger M) : PMF Bool :=
  S.generate.bind fun k => ROM.run (S.play k.1 k.2 (A k.1) []) []

/-- An equivalent finite-domain formulation with a single uniformly sampled table. -/
theorem game_eager [Fintype M] [Fintype S.Commitment] (A : S.Statement → S.Forger M) :
    S.game A = S.generate.bind fun k => (uniform (S.Address M → S.Challenge)).bind
      fun f => (S.play k.1 k.2 (A k.1) []).run f := by
  unfold game
  congr 1
  funext k
  exact
    (ROM.eager_lazy (S.play k.1 k.2 (A k.1) []) []).symm

end Sigma

/-- An instance chooses both the protocol and its message type. -/
structure Instance where
  /-- Underlying three-move protocol. -/
  protocol : Sigma
  /-- Messages need not form a finite type. -/
  Message : Type

/-- Ordinary EUF-CMA. Any previous signing request for the message disqualifies it. -/
def eufCma : CryptoGoal.{1} where
  Instance := fun _ => Instance
  Adversary := fun _ I => I.protocol.Statement → I.protocol.Forger I.Message
  advantage := fun _ I A => winProb (I.protocol.game A)

end
end FiatShamir
