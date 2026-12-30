module

public import Foundation.Isogeny.SQIsign.Wire.HashInput
public import Foundation.Isogeny.SQIsign.Wire.HashPartition
public import Foundation.Isogeny.SQIsign.Wire.Game

/-!
# Classical ROM with arbitrary byte inputs

One random oracle on *all* byte strings handles hash, signing and
verification requests. The adversary may query malformed inputs, keys
different from the challenge key, and repeated inputs.
-/

@[expose] public section

namespace SQIsign.Wire

open CryptoOracle.RandomOracle FiatShamir Foundation.Probability
open scoped Classical
noncomputable section

/-- The public interface exposes byte strings exclusively. -/
inductive HashAttack : Type 1 where
  /-- Submit a message and arbitrary signature bytes. -/
  | submit (m b : Bytes)
  /-- Send any string to the common hash oracle and receive challenge bytes. -/
  | hash (b : Bytes) (k : Bytes → HashAttack)
  /-- Request an encoded signature on any byte string. -/
  | sign (m : Bytes) (k : Bytes → HashAttack)
  /-- Private randomness. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → HashAttack)

namespace Interface

variable {S : Suite} (I : Interface S)

/-- The valid hash inputs associated with one challenge public key. -/
def part (x : S.Key) : Partition (S.Curve × Bytes) Bytes :=
  ⟨I.address x, I.parse x, I.parse_iff x⟩

/-- Honest signing and verification with a shared deterministic byte hash. -/
theorem hash_correct (correct : S.Correct) (k : S.Key × S.Secret)
    (hk : k ∈ S.keygen.support) (m : Bytes) (H : Bytes → S.Challenge) :
    ((I.part k.1).expose (S.sign k.1 k.2 m >>= fun σ =>
      I.verifyBytes (I.key k.1) m (I.encode σ))).run H = PMF.pure true := by
  rw [Partition.expose, Query.run_handle _ _ H (H ∘ I.address k.1) (fun _ => rfl)]
  exact I.verifyBytes_correct correct k hk m _

/-- Real interaction. Only honest hash addresses undergo the fixed encoding. -/
def hashPlay (x : S.Key) (w : S.Secret) :
    HashAttack → List Bytes → Query Bytes S.Challenge Bool
  | .submit m b, log =>
    if m ∈ log then .done false else
      (I.part x).expose (I.verifyBytes (I.key x) m b)
  | .draw μ k, log => .draw μ fun y => hashPlay x w (k y) log
  | .hash b k, log =>
    .ask b fun c => hashPlay x w (k ((word S.params.bits).write c)) log
  | .sign m k, log =>
    ((I.part x).expose (S.sign x w m)).bind fun σ =>
      hashPlay x w (k (I.encode σ)) (m :: log)

/-- Single-key EUF-CMA with no restriction on byte-string hash requests. -/
def hashGame (A : Bytes → HashAttack) : PMF Bool :=
  S.keygen.bind fun k => ROM.run (I.hashPlay k.1 k.2 (A (I.key k.1)) []) []

/-- Translate the unrestricted game to the single-key section. Keep all
other inputs in an independent persistent table sampled by private draws. -/
def translate (x : S.Key) : HashAttack → Table Bytes S.Challenge → Attack S Bytes
  | .submit m b, _ => .submit m b
  | .draw μ k, u => .draw μ fun y => translate x (k y) u
  | .hash b k, u =>
    match (I.part x).get b with
    | some i => .hash i fun c => translate x (k ((word S.params.bits).write c)) u
    | none => .draw (oracle u b) fun z =>
      translate x (k ((word S.params.bits).write z.2)) z.1
  | .sign m k, u => .sign m fun b => translate x (k b) u

/-- Adaptive simulation for arbitrary compatible initial tables and histories. -/
theorem hashPlay_eq (x : S.Key) (w : S.Secret) (p : HashAttack) (log : List Bytes)
    (r u : Table Bytes S.Challenge) (t : Table (S.Curve × Bytes) S.Challenge)
    (a : (I.part x).Agrees r t u) :
    ROM.run (I.hashPlay x w p log) r = ROM.run (I.play x w (I.translate x p u) log) t := by
  induction p generalizing log r u t with
  | submit m b =>
    simp only [hashPlay, translate, play]
    split
    · rfl
    · exact a.expose_run _
  | draw μ k ih =>
    simp only [hashPlay, translate, play, ROM.run]
    exact congrArg (PMF.bind μ) (funext fun y => ih y log _ _ _ a)
  | sign m k ih =>
    simp only [hashPlay, translate, play]
    exact a.expose_bind _ _ _ fun _ _ σ h => ih _ _ _ _ _ h
  | hash b k ih =>
    cases e : (I.part x).get b with
    | some i =>
      have he := ((I.part x).exact_range _ _).mp e
      simp only [hashPlay, translate, e, play, ROM.run]
      rw [← he]
      exact a.step i _ _ fun _ _ c h => ih _ _ _ _ _ h
    | none =>
      simp only [hashPlay, translate, e, play, ROM.run]
      exact a.step_other b e _ _ fun _ _ c h => ih _ _ _ _ _ h

/-- The typed adversary induced by a byte-only program. -/
def translated (A : Bytes → HashAttack) (x : S.Key) : S.Attack Bytes :=
  I.typed x (I.translate x (A (I.key x)) [])

/-- Exact equality of laws, with no message-length or hash-input restriction. -/
theorem hashGame_eq (A : Bytes → HashAttack) :
    I.hashGame A = S.game (I.translated A) := by
  apply congrArg (PMF.bind S.keygen)
  funext k
  rw [I.hashPlay_eq _ _ _ _ _ [] [] (I.part k.1).empty, I.play_eq]
  unfold translated
  congr 1

/-- Transfer to the existing Fiat–Shamir game. -/
theorem hashProtocol_eq (A : Bytes → HashAttack) :
    I.hashGame A = S.protocol.game (fun x => S.expand x (I.translated A x)) :=
  (I.hashGame_eq A).trans (S.game_eq _)

end Interface
end
end SQIsign.Wire
