module

public import Foundation.Isogeny.CSIFish.Authentication

/-!
# EUF-CMA for a public Merkle root

A single adaptive transcript is followed by one of three tests. The first
uses only the root, the second verifies the simple signature against the full
tuple, and the third returns concrete inputs to the Merkle collision game.
-/

@[expose] public section

namespace CSIFish.Merkle.Config

open Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {P : Suite} (T : Config P) {M : Type}

/-- The signing interface discloses the authentication paths with each signature. -/
inductive Attack (M : Type) : Type 1 where
  /-- Final submission. -/
  | submit (m : M) (σ : T.Signature)
  /-- Query the common random oracle. -/
  | hash (i : P.Commitment × M) (k : P.Challenge → Attack M)
  /-- Ask for a signed message and its authentication paths. -/
  | sign (m : M) (k : T.Signature → Attack M)
  /-- Private coins. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → Attack M)

/-- Hash and signing budgets on every path. -/
def Bounded : T.Attack M → Nat → Nat → Prop
  | .submit .., _, _ => True
  | .hash _ k, h, q => 0 < h ∧ ∀ c, Bounded (k c) (h - 1) q
  | .sign _ k, h, q => 0 < q ∧ ∀ σ, Bounded (k σ) h (q - 1)
  | .draw _ k, h, q => ∀ y, Bounded (k y) h q

/-- The fresh-message check is shared by the three tests. -/
def play (s : T.Seed) (a : P.Secret) :
    T.Attack M → List M →
      Query (P.protocol.Address M) P.protocol.Challenge (Option (M × T.Signature))
  | .submit m σ, log => .done (if m ∈ log then none else some (m, σ))
  | .hash i k, log => .ask i fun c => play s a (k c) log
  | .sign m k, log => (T.sign s a m).bind fun σ => play s a (k σ) (m :: log)
  | .draw μ k, log => .draw μ fun y => play s a (k y) log

/-- The public verifier knows the seed and the root. -/
def finish (s : T.Seed) (r : T.Digest) :
    Option (M × T.Signature) → Query (P.protocol.Address M) P.protocol.Challenge Bool
  | none => .done false
  | some (m, σ) => T.verify s r m σ

/-- The simple verifier only uses the response and challenge. -/
def simple (x : P.Key) :
    Option (M × T.Signature) → Query (P.protocol.Address M) P.protocol.Challenge Bool
  | none => .done false
  | some (m, σ) => P.verify x m σ.1

/-- A collision witness, if the authentication data changes a selected curve. -/
def detect (s : T.Seed) (x : P.Key) :
    Option (M × T.Signature) →
      Query (P.protocol.Address M) P.protocol.Challenge (Option (T.Input × T.Input))
  | none => .done none
  | some (_, σ) => .done (T.evidence s x σ)

/-- Ordinary collision predicate, permitting explicit failure. -/
def collides (s : T.Seed) (o : Option (T.Input × T.Input)) : Prop :=
  ∃ z, o = some z ∧ Collision (T.hash s) z

/-- The public key consists of a fresh seed and the corresponding Merkle root. -/
abbrev Forger (M : Type) := T.Seed → T.Digest → T.Attack M

/-- The chosen-message experiment with no direct access to the public tuple. -/
def game (A : T.Forger M) : PMF Bool :=
  T.seed.bind fun s => P.keygen.bind fun k =>
    let r := T.digest s k.1
    ROM.run ((T.play s k.2 (A s r) []).bind (T.finish s r)) []

/-- An algorithm in the independent collision game gets only the public seed. -/
abbrev Finder := T.Seed → PMF (Option (T.Input × T.Input))

/-- The reduction privately generates the signature keys and lazy hash table. -/
def finder (A : T.Forger M) : T.Finder :=
  fun s => P.keygen.bind fun k =>
    ROM.run ((T.play s k.2 (A s (T.digest s k.1)) []).bind (T.detect s k.1)) []

/-- Standard keyed collision advantage. -/
def collisionAdv (B : T.Finder) := mean T.seed fun s => eventProb (B s) (T.collides s)

/-- Give the Merkle adversary its requested openings using the public tuple. -/
def strip (s : T.Seed) (x : P.Key) : T.Attack M → P.Attack M
  | .submit m σ => .submit m σ.1
  | .hash i k => .hash i fun c => strip s x (k c)
  | .sign m k => .sign m fun σ => strip s x (k (T.attach s x σ))
  | .draw μ k => .draw μ fun y => strip s x (k y)

/-- Sample the independent seed locally in the simple signature game. -/
def expand (A : T.Forger M) (x : P.Key) : P.Attack M :=
  .draw T.seed fun s => T.strip s x (A s (T.digest s x))

/-- The wrapper adds no hash or signing queries. -/
theorem bounded (A : T.Forger M) (h q : Nat)
    (budget : ∀ s r, T.Bounded (A s r) h q) (x : P.Key) :
    P.Bounded (T.expand A x) h q := by
  have aux (s : T.Seed) (p : T.Attack M) (i j : Nat) (b : T.Bounded p i j) :
      P.Bounded (T.strip s x p) i j := by
    induction p generalizing i j with
    | submit => trivial
    | hash a k ih =>
      rw [Bounded] at b
      exact ⟨b.1, fun c => ih c _ _ (b.2 c)⟩
    | sign m k ih =>
      rw [Bounded] at b
      exact ⟨b.1, fun σ => ih _ _ _ (b.2 (T.attach s x σ))⟩
    | draw μ k ih => exact fun y => ih y _ _ (b y)
  exact fun s => aux s _ h q (budget s _)

/-- The simple test is exactly the original signing game on the wrapped
adversary, including all intermediate randomness and previous submissions. -/
theorem strip_eq (s : T.Seed) (a : P.Secret) (p : T.Attack M) (log : List M) :
    (T.play s a p log).bind (T.simple (P.publish a)) =
      P.play (P.publish a) a (T.strip s (P.publish a) p) log := by
  induction p generalizing log with
  | submit m σ =>
    by_cases hm : m ∈ log <;>
      simp [play, Query.bind, simple, strip, Suite.play, hm]
    rfl
  | draw μ k ih =>
    simp only [play, Query.bind, strip, Suite.play]
    exact congrArg (Query.draw μ) (funext fun y => ih y log)
  | hash i k ih =>
    simp only [play, Query.bind, strip, Suite.play]
    exact congrArg (Query.ask i) (funext fun c => ih c log)
  | sign m k ih =>
    simp only [play, strip, Suite.play]
    change ((T.attach s (P.publish a) <$> P.sign a m) >>=
        (fun σ => T.play s a (k σ) (m :: log))) >>= T.simple (P.publish a) = _
    erw [bind_assoc, ← bind_pure_comp, bind_assoc]
    exact congrArg (Query.bind (P.sign a m)) (funext fun σ =>
      ih (T.attach s (P.publish a) σ) (m :: log))

end
end CSIFish.Merkle.Config
