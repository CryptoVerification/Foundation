module

public import Foundation.Isogeny.Confirmation.TwoOracles
public import Foundation.Isogeny.GAHEG

/-!
# Group action hashed ElGamal with key confirmation

Figure 10 of Duman et al. uses independent confirmation and key functions.
The challenge restriction is on the entire ciphertext, including its tag.
-/

@[expose] public section

namespace Confirmation

open Isogeny.Hashed Foundation.Probability
open scoped Classical ENNReal
noncomputable section

variable {G X W : Type} [CommGroup G] [MulAction G X] {b n q v : Nat}

/-- The ciphertext consists of the ephemeral point and confirmation tag. -/
abbrev Cipher (X : Type) (n : Nat) := X × BitVec n

/-- Sample the ephemeral action and derive the two independent outputs. -/
def encaps (x : X) (T : X × X → BitVec n) (H : X × X → BitVec b) (pk : X) (r : G) :=
  let z := (r • x, r • pk)
  ((z.1, T z), H z)

/-- Reject an inconsistent confirmation tag. -/
def decaps (T : X × X → BitVec n) (H : X × X → BitVec b) (g : G) (ct : Cipher X n) :=
  let z := (ct.1, g • ct.1)
  if T z = ct.2 then some (H z) else none

theorem correct (x : X) (T : X × X → BitVec n) (H : X × X → BitVec b) (g r : G) :
    decaps T H g (encaps x T H (g • x) r).1 = some (encaps x T H (g • x) r).2 := by
  simp [decaps, encaps, ← mul_smul, mul_comm g r]

theorem altered (T : X × X → BitVec n) (H : X × X → BitVec b) (g : G)
    (ct : X) (d : BitVec n) (ne : d ≠ T (ct, g • ct)) :
    decaps T H g (ct, d) = none := by simp [decaps, ne.symm]

/-- Challenge and permitted key-hash addresses at one fixed tag table. -/
def locations (T : X × X → BitVec n) (g : G) (ct : X) :
    Locations (X × X) Unit (Cipher X n) where
  test := (GAHEG.locations g ct).test
  lookup r := if r = (ct, T (ct, g • ct)) then none else
    if T (r.1, g • r.1) = r.2 then some (r.1, g • r.1) else none
  disjoint r d := by
    split
    · simp
    next e =>
      split
      next ok =>
        intro h
        have eq : r.1 = ct := congrArg Prod.fst (Option.some.inj h)
        exact e (Prod.ext eq (by rw [← ok, eq]))
      · simp

theorem response (T : X × X → BitVec n) (H : X × X → BitVec b) (g : G)
    (ct : X) (r : Cipher X n) :
    (locations T g ct).respond H r =
      if r = (ct, T (ct, g • ct)) then none else decaps T H g r := by
  unfold Locations.respond locations decaps
  dsimp only
  split_ifs <;> rfl

/-- The adversary has no direct access to either oracle table. -/
structure Attack (X W : Type) [Fintype X] [Fintype W] (b n q v : Nat) where
  /-- Start in a publicly fixed basis state. -/
  idle : Register (X × X) b n W
  /-- Public key, complete ciphertext and challenge key. -/
  run : X → Cipher X n → BitVec b → Dual (X × X) b n W (Cipher X n)
  /-- A separate branchwise query bound for each port. -/
  budget : ∀ pk ct k, (run pk ct k).Within q v

variable [Fintype X] [Fintype W] (A : Attack X W b n q v)

/-- Interpret coherent confirmation calls at a fixed table. -/
def Attack.atTable (T : X × X → BitVec n) (pk : X) (ct : Cipher X n) :
    Adversary (X × X) Unit (Cipher X n) (BitVec n × W) b q where
  idle := A.idle
  run k := (A.run pk ct (k ())).interpret T ct
  budget k := Dual.budget _ _ _ (A.budget _ _ (k ()))

/-- The effective tag table visible on valid point pairs. -/
def tags (T : X × X → BitVec n) (g : G) (ct : X) := T (ct, g • ct)

/-- Honest long-term and ephemeral samples together with an independent tag oracle. -/
def game (x : X) (keys coins : PMF G) :
    Game (G × G × (X × X → BitVec n)) (X × X) Unit (Cipher X n) (BitVec n × W) b q where
  sample := keys.bind fun g => coins.bind fun r =>
    (uniform (X × X → BitVec n)).map fun T => (g, r, T)
  addresses z := locations z.2.2 z.1 (z.2.1 • x)
  publicCode z := A.atTable z.2.2 (z.1 • x) (z.2.1 • x, tags z.2.2 z.1 (z.2.1 • x))

end
end Confirmation
