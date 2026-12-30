module

public import Foundation.Isogeny.CSIFish.Merkle
public import Foundation.Isogeny.CSIFish.Game

/-!
# Root-only public keys and signed openings

Only the positive-index curves are stored. A negative challenge authenticates
the same leaf and twists it locally. The base uses no authentication path.
-/

@[expose] public section

namespace CSIFish.Merkle

open Foundation.Probability FiatShamir
open scoped Classical
noncomputable section

/-- Public parameters for the Merkle variant in §5.2, with S − 1 = 2^depth. -/
structure Config (P : Suite) where
  /-- Tree depth. -/
  depth : Nat
  /-- Addressing of the transmitted public tuple. -/
  address : Fin P.keys ≃ Address depth
  /-- Public key of the position-bound hash family. -/
  Seed : Type
  /-- Digest space. -/
  Digest : Type
  /-- Independent public seed per keypair. -/
  seed : PMF Seed
  /-- Leaf and internal hashes use disjoint domains. -/
  hash : Seed → Node P.Curve Digest → Digest

namespace Config

variable {P : Suite} (T : Config P) {M : Type}

/-- Public authentication data at one signed index. -/
abbrev Path := Option (P.Curve × (Fin T.depth → T.Digest))
/-- A simple signature plus openings at precisely its non-base coordinates. -/
abbrev Signature := P.Signature × (Fin P.rounds → T.Path)
/-- Node inputs accepted by the keyed hash function. -/
abbrev Input := Node P.Curve T.Digest

/-- The root published next to the seed. -/
def digest (s : T.Seed) (x : P.Key) := root (T.hash s) [] (x ∘ T.address.symm)

/-- Open the underlying unsigned leaf before applying a twist. -/
def path (s : T.Seed) (x : P.Key) : P.Index → T.Path
  | none => none
  | some (i, _) => some (x i, proof (T.hash s) [] (x ∘ T.address.symm) (T.address i))

/-- Check the requested path, rejecting spurious or absent proofs. -/
def valid (s : T.Seed) (r : T.Digest) : P.Index → T.Path → Prop
  | none, none => True
  | some (i, _), some (y, u) => T.hash s (input (T.hash s) [] (T.address i) y u) = r
  | _, _ => False

/-- The verifier only uses the resulting curve after checking the path. -/
def curve : P.Index → T.Path → P.Curve
  | some (_, true), some (y, _) => P.twist y
  | some (_, false), some (y, _) => y
  | _, _ => P.base

/-- Add the authentication paths to the simple variant. -/
def attach (s : T.Seed) (x : P.Key) (σ : P.Signature) : T.Signature :=
  (σ, fun j => T.path s x (σ.2 j))

/-- Require an exact opening format at every coordinate. -/
def Valid (s : T.Seed) (r : T.Digest) (σ : T.Signature) :=
  ∀ j, T.valid s r (σ.1.2 j) (σ.2 j)

/-- Recompute the curve vector from the signature alone. -/
def recover (σ : T.Signature) : P.Commitment :=
  fun j => P.act (σ.1.1 j) (T.curve (σ.1.2 j) (σ.2 j))

/-- Verify the paths before querying the random oracle. -/
def verify (s : T.Seed) (r : T.Digest) (m : M) (σ : T.Signature) :
    Query (P.protocol.Address M) P.protocol.Challenge Bool :=
  if T.Valid s r σ then
    .ask (T.recover σ, m) fun (c : P.Challenge) => .done (decide (σ.1.2 = c))
  else .done false

/-- Sign using the retained tuple or an equivalent cached Merkle tree. -/
def sign (s : T.Seed) (a : P.Secret) (m : M) :
    Query (P.protocol.Address M) P.protocol.Challenge T.Signature :=
  T.attach s (P.publish a) <$> P.sign a m

theorem path_valid (s : T.Seed) (x : P.Key) (i : P.Index) :
    T.valid s (T.digest s x) i (T.path s x i) := by
  rcases i with _ | ⟨j, b⟩
  · exact True.intro
  · simpa only [path, valid, digest, Function.comp_apply, Equiv.symm_apply_apply] using
      correct (T.hash s) [] (x ∘ T.address.symm) (T.address j)

theorem attached (s : T.Seed) (x : P.Key) (σ : P.Signature) :
    T.Valid s (T.digest s x) (T.attach s x σ) :=
  fun j => T.path_valid s x (σ.2 j)

theorem recover_attach (s : T.Seed) (x : P.Key) (σ : P.Signature) :
    T.recover (T.attach s x σ) = P.recover x σ := by
  funext j
  have eq (i : P.Index) : T.curve i (T.path s x i) = P.select x i := by
    rcases i with _ | ⟨i, _ | _⟩ <;> rfl
  exact congrArg (P.act (σ.1 j)) (eq (σ.2 j))

/-- Honest signatures accepted for every fixed hash, seed and secret. -/
theorem sign_correct (s : T.Seed) (a : P.Secret) (m : M)
    (H : P.protocol.Address M → P.protocol.Challenge) :
    ((T.sign s a m >>= T.verify s (T.digest s (P.publish a)) m).run H) = PMF.pure true := by
  rw [Query.run_bind]
  change ((T.attach s (P.publish a) <$> P.sign a m).run H).bind _ = _
  erw [Query.run_map, PMF.bind_map]
  have e := P.sign_correct a m H
  erw [Query.run_bind] at e
  refine Eq.trans ?_ e
  apply congrArg (PMF.bind _)
  funext σ
  simp only [Function.comp_def, verify, T.attached, ↓reduceIte, T.recover_attach]
  rfl

/-- Rounds where a supplied path changes the effective verification curve. -/
def differences (x : P.Key) (σ : T.Signature) : Finset (Fin P.rounds) :=
  Finset.univ.filter fun j => T.curve (σ.1.2 j) (σ.2 j) ≠ P.select x (σ.1.2 j)

/-- Compare the proof at one position to the authenticated public tuple. -/
def inspect (s : T.Seed) (x : P.Key) : P.Index → T.Path → Option (T.Input × T.Input)
  | some (i, _), some (y, u) =>
    some (compare (T.hash s) [] (T.address i) y u (x i)
      (proof (T.hash s) [] (x ∘ T.address.symm) (T.address i)))
  | _, _ => none

/-- Return a concrete hash input pair if any recovered curve differs. -/
def evidence (s : T.Seed) (x : P.Key) (σ : T.Signature) : Option (T.Input × T.Input) :=
  if h : (T.differences x σ).Nonempty then
    let j := (T.differences x σ).min' h
    T.inspect s x (σ.1.2 j) (σ.2 j)
  else none

private theorem collision (s : T.Seed) (x : P.Key) (i : P.Index) (p : T.Path)
    (ok : T.valid s (T.digest s x) i p) (ne : T.curve i p ≠ P.select x i) :
    ∃ z, T.inspect s x i p = some z ∧ Collision (T.hash s) z := by
  rcases i with _ | ⟨j, b⟩ <;> rcases p with _ | ⟨y, u⟩
  · exact (ne rfl).elim
  · exact ok.elim
  · exact ok.elim
  have diff : y ≠ x j := by
    intro h
    subst y
    cases b <;> exact ne rfl
  refine ⟨_, rfl, binding (T.hash s) [] (T.address j) _ u _ _ diff ?_⟩
  exact Eq.trans ok (Eq.symm (T.path_valid s x (some (j, b))))

/-- A well-formed opening either agrees with the simple verifier or exhibits
a concrete collision for the independently keyed Merkle hash. -/
theorem binding_or_equal (s : T.Seed) (x : P.Key) (σ : T.Signature)
    (ok : T.Valid s (T.digest s x) σ) :
    T.recover σ = P.recover x σ.1 ∨
      ∃ z, T.evidence s x σ = some z ∧ Collision (T.hash s) z := by
  by_cases h : (T.differences x σ).Nonempty
  · right
    rw [evidence, dif_pos h]
    exact T.collision s x _ _ (ok _) (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  left
  funext j
  apply congrArg (P.act (σ.1.1 j))
  exact by_contra fun ne => h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩⟩

end Config
end
end CSIFish.Merkle
