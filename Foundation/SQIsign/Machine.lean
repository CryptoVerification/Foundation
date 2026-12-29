module

public import Foundation.SQIsign.Game
public import Foundation.CHK.PPT.Time

/-!
# Uniform oracle programs for the compressed signature game

The instruction set is shared with CHK. A typing derivation matches the raw
execution tree, including both coin outcomes and every legal oracle reply.
-/

@[expose] public section

namespace SQIsign

open CHK.PPT Foundation.Probability

/-- Fixed encodings at the oracle boundary. Tags separate hash and signing requests. -/
structure Encoding (S : Suite) (M : Type) where
  /-- Public input. -/
  key : S.Key ↪ Cell
  /-- Commitment. -/
  curve : S.Curve ↪ Cell
  /-- Message. -/
  message : M ↪ Cell
  /-- Hash response. -/
  challenge : S.Challenge ↪ Cell
  /-- Compressed signature. -/
  signature : S.Signature ↪ Cell

namespace Encoding

variable {S : Suite} {M : Type} (E : Encoding S M)

/-- The exact typed interaction implemented by a raw trace. Malformed requests
have no derivation. No constructor can introduce a free private PMF draw. -/
inductive Implements : Trace → S.Attack M → Prop where
  /-- Return a message and signature. -/
  | submit (m : M) (σ : S.Signature) :
    Implements (.ret (.pair (E.message m) (E.signature σ))) (.submit m σ)
  /-- Internal instruction. -/
  | step {p A} (ok : Implements p A) : Implements (.step p) A
  /-- Exactly one fair coin. -/
  | flip {k f} (ok : ∀ b, Implements (k b) (f b)) :
    Implements (.flip k) (.draw sampleBit f)
  /-- Hash request and every legal answer. -/
  | hash (a : S.Curve) (m : M) {k f}
      (ok : ∀ c, Implements (k (E.challenge c)) (f c)) :
    Implements (.ask (.pair .nil (.pair (E.curve a) (E.message m))) k) (.hash (a, m) f)
  /-- Signing request and every legal answer. -/
  | sign (m : M) {k f} (ok : ∀ σ, Implements (k (E.signature σ)) (f σ)) :
    Implements (.ask (.pair (.bit true) (E.message m)) k) (.sign m f)

variable {E}

/-- Transport a worst-case instruction clock to both query budgets.
The final verification request is counted separately by the ROM theorem. -/
theorem Implements.budget {p : Trace} {A : S.Attack M} (ok : E.Implements p A)
    (x : S.Key) {n : Nat} (clock : p.Depth n) (h q : Nat) (hh : n ≤ h) (hq : n ≤ q) :
    S.protocol.Bounded (S.expand x A) h q := by
  induction clock generalizing A h q with
  | ret => cases ok; trivial
  | step _ ih =>
    cases ok with
    | step k => exact ih k h q (by omega) (by omega)
  | flip _ ih =>
    cases ok with
    | flip k =>
      rw [Suite.expand, FiatShamir.Sigma.Bounded]
      exact fun b => ih b (k b) h q (by omega) (by omega)
  | ask _ _ ih =>
    cases ok with
    | hash a m k =>
      erw [Suite.expand, FiatShamir.Sigma.Bounded]
      exact ⟨by omega, fun c => ih _ (k c) (h - 1) q (by omega) (by omega)⟩
    | sign m k =>
      rw [Suite.expand, FiatShamir.Sigma.Bounded]
      exact ⟨by omega, fun σ => ih _ (k σ.2) h (q - 1) (by omega) (by omega)⟩
  | weaken _ le ih => exact ih ok h q (le.trans hh) (le.trans hq)

/-- Reuse the static clock inferred from the actual instruction syntax. -/
theorem bounded (E : Encoding S M) (code : Code) (n : Nat) (A : S.Key → S.Attack M)
    (ok : ∀ x, E.Implements (code.run n (E.key x)) (A x)) (x : S.Key) :
    S.protocol.Bounded (S.expand x (A x)) (code.time n) (code.time n) :=
  (ok x).budget x (code.depth n _) _ _ le_rfl le_rfl

end Encoding

/-- A single finite program for the entire parameter family. -/
structure Program (S : Nat → Suite) (M : Nat → Type)
    (E : ∀ n, Encoding (S n) (M n)) where
  /-- No parameter-dependent advice in the instruction tree. -/
  code : Code
  /-- Typed interpretation on a public key. -/
  attack : ∀ n, (S n).Key → (S n).Attack (M n)
  /-- The same program realizes every execution. -/
  runs : ∀ n x, (E n).Implements (code.run n ((E n).key x)) (attack n x)

end SQIsign
