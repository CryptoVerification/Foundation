module

public import Foundation.Isogeny.SeaSign.Protocol

/-!
# The basic SeaSign signing game

Each oracle request is one actual attempt, which may fail. The adversary can
adapt after an abort or request a retry. Only successful signing calls mark
a message as signed. The hash table persists even on rejected attempts.
-/

@[expose] public section

namespace SeaSign.Suite

open Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

variable (P : Suite) {M : Type}

/-- Algorithm 2, including the hash call *before* the range test. -/
def sign (a : P.Secret) (m : M) :
    Query (P.protocol.Address M) P.protocol.Challenge (Option P.Signature) :=
  .draw (uniform P.Nonce) fun f => .ask (P.ephemeral f, m) fun c =>
    .done (P.respond a f c)

/-- Algorithm 3 with bounded, typed response vectors. -/
def verify (x : P.Curve) (m : M) (σ : P.Signature) :
    Query (P.protocol.Address M) P.protocol.Challenge Bool :=
  .ask (P.recover x σ, m) fun (c : P.Challenge) => .done (decide (σ.2 = c))

/-- Every returned signature verifies under the same fixed hash function. -/
theorem sign_correct (a : P.Secret) (m : M) (H : P.protocol.Address M → P.protocol.Challenge)
    (σ : P.Signature) (ok : some σ ∈ ((P.sign a m).run H).support) :
    (P.verify (P.publish a) m σ).run H = PMF.pure true := by
  simp only [sign, Query.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ok
  obtain ⟨f, _, e⟩ := ok
  let c : P.Challenge := H (P.ephemeral f, m)
  change some σ = P.respond a f c at e
  unfold respond at e
  cases hs : P.sample a c f with
  | none => rw [hs] at e; contradiction
  | some z =>
    rw [hs] at e
    have hσ : σ = (z, c) := Option.some.inj e
    have he : P.recover (P.publish a) (z, c) = P.ephemeral f :=
      (P.correct a c z).symm.trans (congrArg P.ephemeral ((P.accepted a c z f).mp hs).symm)
    rw [hσ, verify, he]
    simp [Query.run, c]
    change PMF.pure (decide (c = c)) = PMF.pure true
    simp

/-- Private draws, public hash requests, signing attempts and final submission. -/
inductive Attack (M : Type) : Type 1 where
  /-- A well-formed signature on the target message. -/
  | submit (m : M) (σ : P.Signature)
  /-- One public query. -/
  | hash (i : P.protocol.Address M) (k : P.Challenge → Attack M)
  /-- One attempted signature, with explicit failure. -/
  | sign (m : M) (k : Option P.Signature → Attack M)
  /-- Independent private randomness. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → Attack M)

/-- Pathwise hash and signing-attempt caps. -/
def Bounded : P.Attack M → Nat → Nat → Prop
  | .submit .., _, _ => True
  | .hash _ k, h, q => 0 < h ∧ ∀ c, Bounded (k c) (h - 1) q
  | .sign _ k, h, q => 0 < q ∧ ∀ σ, Bounded (k σ) h (q - 1)
  | .draw _ k, h, q => ∀ y, Bounded (k y) h q

/-- The private signed-message log is extended only on acceptance. -/
def play (a : P.Secret) :
    P.Attack M → List M → Query (P.protocol.Address M) P.protocol.Challenge Bool
  | .submit m σ, log => if m ∈ log then .done false else P.verify (P.publish a) m σ
  | .hash i k, log => .ask i fun c => play a (k c) log
  | .draw μ k, log => .draw μ fun y => play a (k y) log
  | .sign m k, log => (P.sign a m).bind fun σ =>
    play a (k σ) (if σ.isSome then m :: log else log)

/-- All hash queries, including those of failed attempts and final verification. -/
theorem calls (a : P.Secret) (p : P.Attack M) (log : List M) (h q n : Nat)
    (b : P.Bounded p h q) (cap : h + q + 1 ≤ n) : (P.play a p log).Bounded n := by
  induction p generalizing log h q n with
  | submit m σ =>
    rw [play]
    split
    · trivial
    · exact ⟨by omega, fun _ => True.intro⟩
  | hash i k ih =>
    rw [Bounded] at b
    exact ⟨by omega, fun c => ih c _ (h - 1) q (n - 1) (b.2 c) (by omega)⟩
  | draw μ k ih => exact fun y => ih y _ _ _ _ (b y) cap
  | sign m k ih =>
    rw [Bounded] at b
    simp only [play, sign, Query.bind, Query.Bounded]
    exact fun f => ⟨by omega, fun c => ih _ _ h (q - 1) (n - 1) (b.2 _) (by omega)⟩

/-- Adaptive EUF-CMA experiment on the actual transmitted signatures. -/
def game (A : P.Curve → P.Attack M) : PMF Bool :=
  (uniform P.Secret).bind fun a => ROM.run (P.play a (A (P.publish a)) []) []

/-- In the ideal replay a public coin selects abort. Only an accepted
attempt consumes a transcript and programs the simulated random oracle. -/
def expand (x : P.Curve) : P.Attack M → P.protocol.Forger M
  | .submit m σ => .submit m (P.recover x σ, some σ)
  | .hash i k => .hash i fun c => expand x (k c)
  | .draw μ k => .draw μ fun y => expand x (k y)
  | .sign m k => .draw P.coin fun yes => if yes then
      .sign m fun σ => expand x (k σ.2)
    else expand x (k none)

/-- Give the ideal replay enough transcript slots for every possible branch. -/
theorem bounded (x : P.Curve) (p : P.Attack M) (h q b : Nat)
    (budget : P.Bounded p h q) (enough : q ≤ b) :
    P.protocol.Bounded (P.expand x p) h b := by
  induction p generalizing h q b with
  | submit => trivial
  | draw μ k ih => exact fun y => ih y _ _ _ (budget y) enough
  | hash i k ih =>
    rw [Bounded] at budget
    exact ⟨budget.1, fun c => ih c _ _ _ (budget.2 c) enough⟩
  | sign m k ih =>
    rw [Bounded] at budget
    rw [expand, FiatShamir.Sigma.Bounded]
    intro yes
    cases yes with
    | false => exact ih _ _ (q - 1) _ (budget.2 _) (by omega)
    | true => exact ⟨by omega, fun σ => ih σ.2 _ (q - 1) _ (budget.2 σ.2) (by omega)⟩

end
end SeaSign.Suite
