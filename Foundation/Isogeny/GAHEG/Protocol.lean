module

public import Foundation.Isogeny.Hashed.Simulation
public import Mathlib.Algebra.Group.Action.Basic

/-!
# Group action hashed ElGamal KEM (CSIDH-ECIES-KEM)

Duman, Hartmann, Kiltz, Kunzweiler, Lehmann and Riepel, Fig. 3.
Both the encapsulated curve and the shared curve enter the hash.
The two secret distributions can be different.
-/

@[expose] public section

namespace GAHEG

open Isogeny.Hashed Foundation.Probability
open scoped Classical
noncomputable section

variable {G X : Type} [CommGroup G] [MulAction G X] {b : Nat}

/-- Generate a public point and retain the scalar. -/
def gen (x : X) (g : G) := (g • x, g)

/-- The ciphertext is the ephemeral public point. -/
def encaps (x : X) (H : X × X → BitVec b) (pk : X) (r : G) : X × BitVec b :=
  (r • x, H (r • x, r • pk))

/-- The receiver hashes the received ciphertext with its own action on it. -/
def decaps (H : X × X → BitVec b) (g : G) (ct : X) := H (ct, g • ct)

theorem correct (x : X) (H : X × X → BitVec b) (g r : G) :
    decaps H (gen x g).2 (encaps x H (gen x g).1 r).1 =
      (encaps x H (gen x g).1 r).2 := by
  simp only [decaps, gen, encaps, ← mul_smul, mul_comm g r]

/-- One test and an adaptive decapsulation oracle excluding the test ciphertext. -/
def locations (g : G) (ct : X) : Locations (X × X) Unit X where
  test := ⟨fun _ => (ct, g • ct), fun _ _ _ => Subsingleton.elim _ _⟩
  lookup y := if y = ct then none else some (y, g • y)
  disjoint y d := by
    split
    · simp
    next h => exact fun eq => h (congrArg Prod.fst (Option.some.inj eq))

theorem challenge (x : X) (H : X × X → BitVec b) (g r : G) :
    H ((locations g (r • x)).test ()) = (encaps x H (gen x g).1 r).2 :=
  correct x H g r

theorem answer (H : X × X → BitVec b) (g : G) (ct y : X) :
    (locations g ct).respond H y = if y = ct then none else some (decaps H g y) := by
  by_cases he : y = ct <;> simp [Locations.respond, locations, he, decaps]

variable {W : Type} [Fintype X] [Fintype W] {q : Nat}

/-- A distinguisher sees the public key, ciphertext and one test key. -/
abbrev Attack (X W : Type) [Fintype X] [Fintype W] (b q : Nat) :=
  X → X → Adversary (X × X) Unit X W b q

/-- IND-CCA with arbitrary independent sampling laws and a coherent hash oracle. -/
def game (x : X) (keys coins : PMF G) (A : Attack X W b q) :
    Game (G × G) (X × X) Unit X W b q where
  sample := keys.bind fun g => coins.map (g, ·)
  addresses z := locations z.1 (z.2 • x)
  publicCode z := A (z.1 • x) (z.2 • x)

end
end GAHEG
