module

public import Foundation.Isogeny.CSIFish.Protocol

/-!
# Adaptive chosen-message experiment on transmitted CSI-FiSh signatures

The signing oracle returns the responses and signed indices. The verifier
reconstructs the curve vector internally, including at the final submission.
-/

@[expose] public section

namespace CSIFish.Suite

open Foundation.Probability FiatShamir
open scoped Classical
noncomputable section

variable (P : Suite) {M : Type}

/-- Algorithm 3, with a fresh uniform vector and a single vector-valued hash. -/
def sign (a : P.Secret) (m : M) : Query (P.Commitment × M) P.Challenge P.Signature :=
  .draw (uniform P.Scalars) fun b => .ask (P.ephemeral b, m) fun c =>
    .done (P.respond a b c, c)

/-- Algorithm 4, with no commitment supplied by the caller. -/
def verify (x : P.Key) (m : M) (σ : P.Signature) :
    Query (P.Commitment × M) P.Challenge Bool :=
  .ask (P.recover x σ, m) fun c => .done (decide (σ.2 = c))

/-- Correct even if the random oracle is replaced by any fixed function. -/
theorem sign_correct (a : P.Secret) (m : M) (H : P.Commitment × M → P.Challenge) :
    ((P.sign a m >>= P.verify (P.publish a) m).run H) = PMF.pure true := by
  rw [Query.run_bind]
  simp [sign, verify, Query.run, P.correct, PMF.bind_const]

/-- Adaptive access to signing and public hashing with private coins. -/
inductive Attack (M : Type) : Type 1 where
  /-- Return a candidate on a message. -/
  | submit (m : M) (σ : P.Signature)
  /-- Ask the public oracle about a vector of curves and a message. -/
  | hash (i : P.Commitment × M) (k : P.Challenge → Attack M)
  /-- The signature contains no commitment vector. -/
  | sign (m : M) (k : P.Signature → Attack M)
  /-- Private randomness. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → Attack M)

/-- Pathwise limits on public hash queries and signing requests. -/
def Bounded : P.Attack M → Nat → Nat → Prop
  | .submit .., _, _ => True
  | .hash _ k, h, q => 0 < h ∧ ∀ c, Bounded (k c) (h - 1) q
  | .sign _ k, h, q => 0 < q ∧ ∀ σ, Bounded (k σ) h (q - 1)
  | .draw _ k, h, q => ∀ y, Bounded (k y) h q

/-- Honest signing and final verification share the public oracle. -/
def play (x : P.Key) (a : P.Secret) :
    P.Attack M → List M → Query (P.protocol.Address M) P.protocol.Challenge Bool
  | .submit m σ, log => if m ∈ log then .done false else P.verify x m σ
  | .hash i k, log => .ask i fun c => play x a (k c) log
  | .sign m k, log => (P.sign a m).bind fun σ => play x a (k σ) (m :: log)
  | .draw μ k, log => .draw μ fun y => play x a (k y) log

/-- EUF-CMA on the transmitted fields with one key and a persistent oracle. -/
def game (A : P.Key → P.Attack M) : PMF Bool :=
  P.keygen.bind fun k => ROM.run (P.play k.1 k.2 (A k.1) []) []

/-- Translate to the general game, recomputing only the last commitment vector. -/
def expand (x : P.Key) : P.Attack M → P.protocol.Forger M
  | .submit m σ => .submit m (P.recover x σ, σ)
  | .hash i k => .hash i fun c => expand x (k c)
  | .sign m k => .sign m fun σ => expand x (k σ.2)
  | .draw μ k => .draw μ fun y => expand x (k y)

theorem bounded (x : P.Key) (p : P.Attack M) (h q : Nat) (b : P.Bounded p h q) :
    P.protocol.Bounded (P.expand x p) h q := by
  induction p generalizing h q with
  | submit => trivial
  | hash i k ih =>
    rw [Bounded] at b
    exact ⟨b.1, fun c => ih c _ _ (b.2 c)⟩
  | sign m k ih =>
    rw [Bounded] at b
    exact ⟨b.1, fun σ => ih σ.2 _ _ (b.2 σ.2)⟩
  | draw μ k ih => exact fun y => ih y _ _ (b y)

/-- The laws agree at every partial table and every signed-message log. -/
theorem play_eq (x : P.Key) (a : P.Secret) (p : P.Attack M) (log : List M)
    (t : P.protocol.Cache M) :
    ROM.run (P.play x a p log) t =
      ROM.run (P.protocol.play x a (P.expand x p) log) t := by
  induction p generalizing log t with
  | submit m σ =>
    by_cases h : m ∈ log
    · simp [play, expand, FiatShamir.Sigma.play, h, ROM.run]
    simp only [play, expand, FiatShamir.Sigma.play, h, ↓reduceIte, verify,
      FiatShamir.Sigma.verify, ROM.run]
    apply congrArg (PMF.bind _)
    funext z
    simp [protocol, check]
  | hash i k ih =>
    simp only [play, expand, FiatShamir.Sigma.play, ROM.run]
    exact congrArg (PMF.bind _) (funext fun z => ih z.2 log z.1)
  | sign m k ih =>
    simp only [play, expand, FiatShamir.Sigma.play, sign, FiatShamir.Sigma.sign,
      Query.bind, ROM.run]
    change _ = (P.commit a).bind _
    erw [commit, PMF.bind_map]
    apply congrArg (PMF.bind (uniform P.Scalars))
    funext b
    apply congrArg (PMF.bind _)
    funext z
    change _ = (PMF.pure (P.respond a b z.2, z.2)).bind _
    erw [PMF.pure_bind]
    exact ih _ _ _
  | draw μ k ih =>
    simp only [play, expand, FiatShamir.Sigma.play, ROM.run]
    exact congrArg (PMF.bind μ) (funext fun y => ih y log t)

theorem game_eq (A : P.Key → P.Attack M) :
    P.game A = P.protocol.game (fun x => P.expand x (A x)) :=
  congrArg (PMF.bind P.keygen) (funext fun k => P.play_eq k.1 k.2 (A k.1) [] [])

end
end CSIFish.Suite
