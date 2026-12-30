module

public import Foundation.Isogeny.SQIsign.Wire.Bridge
public import Foundation.Isogeny.SQIsign.Wire.Normalize

/-!
# EUF-CMA with arbitrary signature bytes

Public keys and signing replies are byte strings. The adversary can submit
*any* string, including bad lengths and invalid non-canonical encodings.
Hash queries use the suite's original typed addresses.
-/

@[expose] public section

namespace SQIsign.Wire

open FiatShamir Foundation.Probability
open scoped Classical
noncomputable section

/-- The adversary's interface in the byte-string game. -/
inductive Attack (S : Suite) (M : Type) : Type 1 where
  /-- Submit an arbitrary message and byte string. -/
  | submit (m : M) (b : Bytes)
  /-- Ask the common hash oracle. -/
  | hash (i : S.Curve × M) (k : S.Challenge → Attack S M)
  /-- Receive encoded signatures. -/
  | sign (m : M) (k : Bytes → Attack S M)
  /-- Private randomness. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → Attack S M)

namespace Interface

variable {S : Suite} {M : Type} (I : Interface S)

/-- Adaptively interleave signing, hashing and private draws. -/
def play (x : S.Key) (w : S.Secret) :
    Attack S M → List M → Query (S.Curve × M) S.Challenge Bool
  | .submit m b, log => if m ∈ log then .done false else I.verifyBytes (I.key x) m b
  | .draw μ k, log => .draw μ fun y => play x w (k y) log
  | .hash i k, log => .ask i fun c => play x w (k c) log
  | .sign m k, log => (S.sign x w m).bind fun σ => play x w (k (I.encode σ)) (m :: log)

/-- Single-key EUF-CMA experiment with a persistent classical random oracle. -/
def game (A : Bytes → Attack S M) : PMF Bool :=
  S.keygen.bind fun k => ROM.run (I.play k.1 k.2 (A (I.key k.1)) []) []

/-- On decoding failure the typed verifier rejects before calling Kani or hashing. -/
def candidate (x : S.Key) (b : Bytes) : S.Signature :=
  (I.decode b).getD (0, ⟨x.1, invalidMatrix _, x.2, x.2⟩)

theorem verify_eq (x : S.Key) (m : M) (b : Bytes) :
    I.verify x m b = S.verify x m (I.candidate x b) := by
  unfold verify candidate
  cases I.decode b with
  | none => simp [Suite.verify, Suite.recover, invalidMatrix_ne]
  | some σ => rfl

/-- Translate only the public interface, preserving all queries and draws. -/
def typed (x : S.Key) : Attack S M → S.Attack M
  | .submit m b => .submit m (I.candidate x b)
  | .draw μ k => .draw μ fun y => typed x (k y)
  | .hash i k => .hash i fun c => typed x (k c)
  | .sign m k => .sign m fun σ => typed x (k (I.encode σ))

/-- Exact tree equality, including the query trace on invalid submissions. -/
theorem play_eq (x : S.Key) (w : S.Secret) (p : Attack S M) (log : List M) :
    I.play x w p log = S.play x w (I.typed x p) log := by
  induction p generalizing log with
  | submit m b => simp only [play, typed, Suite.play, I.verifyBytes_key, I.verify_eq]
  | draw μ k ih => simp only [play, typed, Suite.play, ih]
  | hash i k ih => simp only [play, typed, Suite.play, ih]
  | sign m k ih => simp only [play, typed, Suite.play, ih]

/-- No loss or additional oracle calls in the transfer to the typed game. -/
theorem game_eq (A : Bytes → Attack S M) :
    I.game A = S.game (fun x => I.typed x (A (I.key x))) := by
  simp only [game, Suite.game, I.play_eq]

/-- Reuse the generic Fiat–Shamir game through the existing SQIsign bridge. -/
theorem protocol_eq (A : Bytes → Attack S M) :
    I.game A = S.protocol.game (fun x => S.expand x (I.typed x (A (I.key x)))) :=
  (I.game_eq A).trans (S.game_eq _)

end Interface
end
end SQIsign.Wire
