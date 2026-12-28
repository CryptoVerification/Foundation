module

public import Foundation.CHK.PPT.Interaction
public import Foundation.CHK.PPT.Wiring
public import Foundation.CHK.Security

/-!
# CHK calling conventions and component costs

The two cryptographic components supply fixed programs. Their certificates concern only
individual operations on encoded inputs. All calls, including tests for equality and freshness,
must terminate within the common per-operation cap.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability

/-- Encode an ordered pair componentwise. -/
def prod {X Y : Type} (f : X → Cell) (g : Y → Cell) (p : X × Y) :=
  Cell.pair (f p.1) (g p.2)

/-- Use the empty cell for absence and a pair for presence. -/
def opt {X : Type} (f : X → Cell) : Option X → Cell
  | none => .nil
  | some x => .pair .nil (f x)

variable {S : SignatureScheme ProbComp} {I : IBE S.PublicKey S.Message}

/-- Each cryptographic type has a fixed unambiguous machine representation. -/
structure Layout (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message) where
  /-- Signature verification keys, also used as IBE identities. -/
  vk : S.PublicKey ↪ Cell
  /-- One-time signing keys. -/
  sk : S.SecretKey ↪ Cell
  /-- IBE ciphertexts, also used as signed messages. -/
  ct : S.Message ↪ Cell
  /-- One-time signatures. -/
  sig : S.Signature ↪ Cell
  /-- IBE public parameters. -/
  pk : I.PublicKey ↪ Cell
  /-- IBE master secrets. -/
  master : I.MasterKey ↪ Cell
  /-- IBE decryption keys. -/
  key : I.PrivateKey ↪ Cell
  /-- Plaintexts. -/
  msg : I.Message ↪ Cell

namespace Layout

variable (E : Layout S I)

/-- Encode the signed ciphertext and its signature. -/
def signed := prod E.ct E.sig
/-- Encode the full CHK ciphertext with its verification key. -/
def cipher := prod E.vk E.signed
/-- Encode the verification and signing keys together. -/
def keys := prod E.vk E.sk
/-- Encode the public parameters and master secret together. -/
def setup := prod E.pk E.master
/-- Pack two candidate messages and private state. -/
def choice {X : Type} (state : X → Cell) := prod E.msg (prod E.msg state)
/-- Encode a decryption reply, including rejection. -/
def answer := opt E.msg

end Layout

/-- Finite local routines. The decryption routine propagates a missing key as rejection. -/
structure Library where
  /-- Generate a fresh one-time key pair. -/
  keygen : Code
  /-- Sign an IBE ciphertext. -/
  sign : Code
  /-- Check the signature in a CHK ciphertext. -/
  verify : Code
  /-- Compare two identities. -/
  same : Code
  /-- Compare a signed pair with an optional previous pair. -/
  fresh : Code
  /-- Generate the IBE public parameters and master secret. -/
  setup : Code
  /-- Derive the decryption key for a given identity. -/
  extract : Code
  /-- Decrypt with an optional key, rejecting a missing key. -/
  decrypt : Code
  /-- Encrypt a plaintext under an identity. -/
  encrypt : Code

open scoped Classical in
/-- Exact component semantics and worst-case times on all well-typed inputs. -/
structure ImplementsLibrary (L : Library) (E : Layout S I) (n t : Nat) : Prop where
  /-- Match the joint key distribution. -/
  keygen : Runs closed (L.keygen.run n .nil) t (S.keygen.map E.keys)
  /-- Match signing on every key and ciphertext. -/
  sign : ∀ sk ct, Runs closed (L.sign.run n (.pair (E.sk sk) (E.ct ct))) t
    ((S.sign sk ct).map E.sig)
  /-- Return the specified verification bit. -/
  verify : ∀ q, Runs closed (L.verify.run n (E.cipher q)) t
    (PMF.pure (.bit (S.verify q.1 q.2.1 q.2.2)))
  /-- Decide equality of identities. -/
  same : ∀ vk id, Runs closed (L.same.run n (.pair (E.vk vk) (E.vk id))) t
    (PMF.pure (.bit (decide (id = vk))))
  /-- Accept exactly the pairs distinct from the previous signed pair. -/
  fresh : ∀ prev pair,
    Runs closed (L.fresh.run n (.pair (opt E.signed prev) (E.signed pair))) t
      (PMF.pure (.bit (decide (some pair ≠ prev))))
  /-- Match the joint distribution of IBE parameters and secrets. -/
  setup : Runs closed (L.setup.run n .nil) t (I.setup.map E.setup)
  /-- Return the encoded key for each identity. -/
  extract : ∀ master id, Runs closed (L.extract.run n (.pair (E.master master) (E.vk id))) t
    (PMF.pure (opt E.key (some (I.extract master id))))
  /-- Preserve both decryption outcomes and missing-key rejection. -/
  decrypt : ∀ key ct, Runs closed (L.decrypt.run n (.pair (opt E.key key) (E.ct ct))) t
    (PMF.pure (E.answer (key.bind fun k => I.decrypt k ct)))
  /-- Match the ciphertext distribution on all valid inputs. -/
  encrypt : ∀ pk vk m, Runs closed
    (L.encrypt.run n (.pair (E.pk pk) (.pair (E.vk vk) (E.msg m)))) t
    ((I.encrypt pk vk m).map E.ct)

/-- Both stages are uniform machine programs. -/
abbrev Stages := Code × Code

/-- The state representation is private to the pair of programs. -/
structure Source (E : Layout S I) (A : INDCCA2Adversary (scheme S I))
    (P : Stages) (n t : Nat) where
  /-- Encode private state shared by the two stages. -/
  state : A.State → Cell
  /-- Implement message selection with access to decryption. -/
  choose : ∀ pk, Implements E.cipher E.answer (E.choice state)
    (P.1.run n (E.pk pk)) (A.choose pk) t
  /-- Implement the second stage from the saved state and challenge. -/
  guess : ∀ s ct, Implements E.cipher E.answer Cell.bit
    (P.2.run n (.pair (state s) (E.cipher ct))) (A.guess s ct) t

/-- Feed a subprogram a selected input while retaining the caller's frame for its handler. -/
def protect (arg : Wire) (body service : Code) := Code.catchCalls (.feed arg body) service

theorem protect_runs {Q R X W : Type} {req : Q → Cell} {resp : R → Cell} {out : X → Cell}
    {tree : Query Q R X} {x : Cell} {n t cap fee : Nat} {body service : Code}
    (arg : Wire) (h : Implements req resp out (body.run n (arg.read x)) tree t)
    (o : Oracle) (answer : Q → R) (flag : Q → Option W) (w : W → Cell)
    (hs : ∀ q, Runs o (service.run n (.pair x (req q))) fee
      (PMF.pure (reaction w resp answer flag q)))
    (le : arg.cost + t * (fee + 1) + 2 ≤ cap) :
    Runs o ((protect arg body service).run n x) cap
      ((tree.monitor answer flag).map (tag w out)) := by
  let f := fun q => service.run n (.pair x q)
  have ha := arg.runs closed n x
  have hr := h.intercept o f fee answer flag w hs
  unfold protect Code.feed
  rw [Code.run, Code.run, Trace.intercept, ha.time.closed_intercept]
  refine Runs.mono (Runs.step (Runs.step (Runs.thenDo (ha.localize o) ?_))) le
  exact hr

end CHK.PPT
