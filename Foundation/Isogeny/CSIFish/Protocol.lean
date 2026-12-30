module

public import Foundation.FiatShamir

/-!
# CSI-FiSh with signed public-key indices

The simple variant in Figure 3 of Beullens, Kleinjung and Vercauteren (2019).
The class group acts on curve classes. We need freeness only at the base point
and the twist identity only on its orbit.
-/

@[expose] public section

namespace CSIFish

open Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

/-- Public parameters for the simple variant. The intended scalar group
is the additive group of residues modulo the class number. -/
structure Suite where
  /-- Scalar group. -/
  G : Type
  /-- Addition represents composition of ideal classes. -/
  [group : AddCommGroup G]
  /-- Canonical, uniformly samplable representatives. -/
  [finite : Fintype G]
  /-- Curve classes with equality up to the intended isomorphism. -/
  Curve : Type
  /-- Distinguished starting class. -/
  base : Curve
  /-- Class group action. -/
  act : G → Curve → Curve
  /-- Zero acts trivially. -/
  zero : ∀ x, act 0 x = x
  /-- The action respects composition. -/
  add : ∀ a b x, act (a + b) x = act a (act b x)
  /-- Different exponents move the base to different classes. -/
  free : Function.Injective (fun a => act a base)
  /-- Public operation on a curve. -/
  twist : Curve → Curve
  /-- Quadratic twisting represents inversion on the base orbit. -/
  neg : ∀ a, twist (act a base) = act (-a) base
  /-- Number of transmitted curves, S − 1 in Figure 3. -/
  keys : Nat
  /-- Number of parallel rounds. -/
  rounds : Nat

attribute [instance] Suite.group Suite.finite

namespace Suite

variable (P : Suite)

/-- One signed index. The base has a single encoding. -/
abbrev Index := Option (Fin P.keys × Bool)
/-- Private scalars, one per transmitted key. -/
abbrev Secret := Fin P.keys → P.G
/-- Public curves, omitting the base and all twists. -/
abbrev Key := Fin P.keys → P.Curve
/-- Vector of challenge indices. -/
abbrev Challenge := Fin P.rounds → P.Index
/-- Vector of ephemeral scalars or final responses. -/
abbrev Scalars := Fin P.rounds → P.G
/-- Vector of ephemeral curves. -/
abbrev Commitment := Fin P.rounds → P.Curve
/-- Transmitted values in the order of Algorithm 3. -/
abbrev Signature := P.Scalars × P.Challenge

/-- Key generation from the independent private scalars. -/
def publish (a : P.Secret) : P.Key := fun i => P.act (a i) P.base

/-- Algorithm 2 with fresh independent uniform scalars. -/
def keygen := (uniform P.Secret).map fun a => (P.publish a, a)

/-- Public curve selected by an index, including its sign. -/
def select (x : P.Key) : P.Index → P.Curve
  | none => P.base
  | some (i, false) => x i
  | some (i, true) => P.twist (x i)

/-- Scalar selected by the same index. -/
def scalar (a : P.Secret) : P.Index → P.G
  | none => 0
  | some (i, false) => a i
  | some (i, true) => -a i

theorem selected (a : P.Secret) (j : P.Index) :
    P.select (P.publish a) j = P.act (P.scalar a j) P.base := by
  rcases j with _ | ⟨i, _ | _⟩
  · exact (P.zero _).symm
  · rfl
  · exact P.neg _

/-- Ephemeral classes hashed with the message. -/
def ephemeral (b : P.Scalars) : P.Commitment := fun i => P.act (b i) P.base

/-- Response vector for the given challenge. -/
def respond (a : P.Secret) (b : P.Scalars) (c : P.Challenge) : P.Scalars :=
  fun i => b i - P.scalar a (c i)

/-- Commitments reconstructed by Algorithm 4. -/
def recover (x : P.Key) (σ : P.Signature) : P.Commitment :=
  fun i => P.act (σ.1 i) (P.select x (σ.2 i))

theorem correct (a : P.Secret) (b : P.Scalars) (c : P.Challenge) :
    P.recover (P.publish a) (P.respond a b c, c) = P.ephemeral b := by
  funext i
  simp only [recover, selected, respond, ← P.add, sub_add_cancel, ephemeral]

theorem injective : Function.Injective P.ephemeral := by
  intro b b' h
  exact funext fun i => P.free (congrFun h i)

/-- The response is unique given an honestly generated public key, the
commitments and the verifier's challenge. -/
theorem unique (a : P.Secret) (c : P.Challenge) (r s : P.Scalars)
    (h : P.recover (P.publish a) (r, c) = P.recover (P.publish a) (s, c)) : r = s := by
  funext i
  have e := congrFun h i
  simp only [recover, selected, ← P.add] at e
  exact add_right_cancel (P.free e)

/-- First move, retaining the signing key and nonces as private state. -/
def commit (a : P.Secret) :=
  (uniform P.Scalars).map fun b => (P.ephemeral b, a, b)

/-- Acceptance also binds the transmitted challenge to the verifier coins. -/
def check (x : P.Key) (u : P.Commitment) (c : P.Challenge) (σ : P.Signature) : Bool :=
  decide (σ.2 = c ∧ P.recover x σ = u)

/-- Public-coin protocol with the challenge duplicated inside the response.
The extra copy lets generic signing return exactly the transmitted pair. -/
def protocol : FiatShamir.Sigma where
  Statement := P.Key
  Witness := P.Secret
  Commitment := P.Commitment
  State := P.Secret × P.Scalars
  Challenge := P.Challenge
  Response := P.Signature
  relation := fun x a => P.publish a = x
  generate := P.keygen
  valid := by
    intro k hk
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hk
    rfl
  commit := fun _ => P.commit
  respond := fun ab c => PMF.pure (P.respond ab.1 ab.2 c, c)
  check := P.check

end Suite
end
end CSIFish
