module

public import Foundation.Isogeny.SeaSign.Sampling

/-!
# SeaSign with aborts, Figure 1

The public action uses explicit signed products of split-prime classes.
The action may have many exponent representatives. Neither injectivity
of the box nor a statistical mixing condition is used for correctness.
-/

@[expose] public section

namespace SeaSign

open Foundation.Probability FiatShamir CSIDH
open scoped Classical ENNReal
noncomputable section

/-- Parameters for SeaSign's basic binary-challenge scheme. -/
structure Suite extends Shape where
  /-- Group of invertible ideal classes. -/
  G : Type
  /-- The group is abelian. -/
  [group : CommGroup G]
  /-- Curve domain with faithful public encoding. -/
  Curve : Type
  /-- Ideal class action on admissible curves. -/
  [action : MulAction G Curve]
  /-- Public list of split-prime ideal classes. -/
  prime : Fin n → G
  /-- Starting curve. -/
  base : Curve

attribute [instance] Suite.group Suite.action

namespace Suite

variable (P : Suite)

/-- One ephemeral curve per parallel round. -/
abbrev Commitment := Fin P.t → P.Curve
/-- Response vector and challenge bits in the transmitted order. -/
abbrev Signature := P.Response × P.Challenge

/-- Public key for a uniformly sampled exponent vector. -/
def publish (a : P.Secret) := classOf P.prime a • P.base

/-- A fresh secret in the small box, with its public curve. -/
def keygen := (uniform P.Secret).map fun a => (P.publish a, a)

/-- Public first move of the protocol. -/
def ephemeral (f : P.Nonce) : P.Commitment := fun j => classOf P.prime (f j) • P.base

/-- The private nonce is retained until the hash request is answered. -/
def commit (a : P.Secret) := (uniform P.Nonce).map fun f => (P.ephemeral f, a, f)

/-- A signing request can return an explicit failure. -/
def respond (a : P.Secret) (f : P.Nonce) (c : P.Challenge) : Option P.Signature :=
  (P.sample a c f).map fun z => (z, c)

/-- Reconstruction from the public curve and the transmitted fields only. -/
def recover (x : P.Curve) (σ : P.Signature) : P.Commitment :=
  fun j => classOf P.prime (σ.1 j) • (if σ.2 j then x else P.base)

theorem product (a : P.Secret) (c : P.Challenge) (z : P.Response) (j : Fin P.t) :
    classOf P.prime (P.pad a c z j) =
      classOf P.prime (z j) * (if c j then classOf P.prime a else 1) := by
  unfold classOf
  generalize List.finRange P.n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Shape.centered, zpow_add]
    cases c j <;> simp [mul_mul_mul_comm]

/-- When sampling accepts, reconstruction agrees with the entire vector
queried before the rejection decision. -/
theorem correct (a : P.Secret) (c : P.Challenge) (z : P.Response) :
    P.ephemeral (P.pad a c z) = P.recover (P.publish a) (z, c) := by
  funext j
  simp only [ephemeral, product, recover, publish, mul_smul]
  split <;> simp_all

/-- Acceptance binds the copied challenge and rejects all absent responses. -/
def check (x : P.Curve) (u : P.Commitment) (c : P.Challenge) :
    Option P.Signature → Bool
  | none => false
  | some σ => decide (σ.2 = c ∧ P.recover x σ = u)

/-- The generic two-challenge argument needs only the checker, key law and
challenge space. We also record the actual honest protocol including aborts. -/
def protocol : FiatShamir.Sigma where
  Statement := P.Curve
  Witness := P.Secret
  Commitment := P.Commitment
  State := P.Secret × P.Nonce
  Challenge := P.Challenge
  Response := Option P.Signature
  relation := fun x a => P.publish a = x
  generate := P.keygen
  valid := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hk
    rfl
  commit := fun _ => P.commit
  respond := fun af c => PMF.pure (P.respond af.1 af.2 c)
  check := P.check

/-- Simulator for an accepted attempt, using just the public key. -/
def simulate (x : P.Curve) : PMF P.protocol.Transcript :=
  (uniform P.Challenge).bind fun c => (uniform P.Response).map fun z =>
    (P.recover x (z, c), c, some (z, c))

/-- The commitment and challenge of a rejected trial are hidden. -/
def visible (a : P.Secret) (c : P.Challenge) (f : P.Nonce) :
    Option P.protocol.Transcript :=
  (P.respond a f c).map fun σ => (P.ephemeral f, c, some σ)

/-- Joint distribution of the failure flag and the whole accepted transcript,
before considering previous random-oracle assignments. -/
theorem simulation (a : P.Secret) :
    ((uniform P.Nonce).bind fun f => (uniform P.Challenge).map fun c => P.visible a c f) =
      P.coin.bind fun yes =>
        if yes then (P.simulate (P.publish a)).map some else PMF.pure none := by
  have fixed (c : P.Challenge) :
      (uniform P.Nonce).map (P.visible a c) =
        (P.law a c).map (fun o => o.map fun z =>
          (P.recover (P.publish a) (z, c), c, some (z, c))) := by
    rw [Shape.law, PMF.map_comp]
    apply congrArg (fun f => (uniform P.Nonce).map f)
    funext f
    simp only [Function.comp_apply, visible, respond]
    cases e : P.sample a c f with
    | none => rfl
    | some z =>
      rw [(P.accepted a c z f).mp e, P.correct]
      rfl
  conv_lhs => simp only [PMF.map]
  rw [PMF.bind_comm]
  change ((uniform P.Challenge).bind fun c => (uniform P.Nonce).map (P.visible a c)) = _
  simp only [fixed, Shape.rejection, PMF.map_bind]
  erw [PMF.bind_comm (uniform P.Challenge)]
  apply congrArg (PMF.bind _)
  funext yes
  cases yes <;> simp [simulate, PMF.map_comp, PMF.map_bind, Function.comp_def,
    PMF.pure_map]
  · exact PMF.bind_const _ _
  · rfl

theorem challenge_error :
    P.protocol.knowledgeError = ((2 ^ P.t : Nat) : ℝ≥0∞)⁻¹ := by
  change (Fintype.card P.Challenge : ℝ≥0∞)⁻¹ = _
  simp [Shape.Challenge]

end Suite
end
end SeaSign
