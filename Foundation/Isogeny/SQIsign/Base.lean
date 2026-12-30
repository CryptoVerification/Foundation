module

public import Foundation.Isogeny.SQIsign.Base.Count
public import Foundation.Isogeny.SQIsign.Base.LI
public import Foundation.Isogeny.SQIsign.Base.LIII
public import Foundation.Isogeny.SQIsign.Base.LV

/-!
# Public starting bases from SQIsign §4.7

Both public precisions, the distinguished point and the three published
abscissae are certified over the concrete field of each parameter set.
-/

@[expose] public section

namespace SQIsign.Base

open Isogeny Isogeny.Modulus Hints

variable {s : Parameters} [Modulus s.p] {k c : Nat}

/-- The starting table at its stated level, including full torsion generation. -/
structure Verified (s : Parameters) [Modulus s.p] (k c : Nat) (T : Data)
    (B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))) : Prop where
  /-- The level and the maximal two-power precision agree. -/
  parameters : s.Valid (k + 1) c
  /-- All natural-number representatives are in range. -/
  bounds : ∀ a ∈ [T.x, T.y, T.z, T.u, T.v], a.1 < s.p ∧ a.2 < s.p
  /-- First abscissa. -/
  first : X B.p = Pair.read s.p T.x
  /-- Second abscissa. -/
  second : X B.q = Pair.read s.p T.y
  /-- Relative sign. -/
  difference : X (B.p - B.q) = Pair.read s.p T.z
  /-- Orientation of the distinguished two-torsion point. -/
  terminal : (2 ^ k : Nat) • B.q = marked (Data.regular s.p)
  /-- Unique coordinates on the full torsion group. -/
  full : ∀ P, (2 ^ (k + 1) : Nat) • P = 0 → ∃! z, Torsion.coordinates B z = P

theorem verified (T : Data) (h : T.check s.p k = true) (v : s.Valid (k + 1) c) :
    Verified s k c T (T.basis h) :=
  ⟨v, (T.valid h).bounds, rfl, rfl, (T.valid h).difference, (T.valid h).terminal, complete _⟩

set_option exponentiation.threshold 1024 in
theorem LI.verified : Verified levelI 323 3 LI.table LI.basis :=
  Base.verified LI.table LI.checked Parameters.validI

set_option exponentiation.threshold 1024 in
theorem LIII.verified : Verified levelIII 499 27 LIII.table LIII.basis :=
  Base.verified LIII.table LIII.checked Parameters.validIII

set_option exponentiation.threshold 1024 in
theorem LV.verified : Verified levelV 663 17 LV.table LV.basis :=
  Base.verified LV.table LV.checked Parameters.validV

/-- For every odd-degree key map with a verified dual, restricting its image
to challenge precision yields kernels of the specified order for every word. -/
theorem Verified.challenge {T : Data} {B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))}
    (v : Verified s k c T B) {A : K s.p} {d : Nat} (φ : Points (0 : K s.p) →+ Points A)
    (dual : Points A →+ Points (0 : K s.p)) (odd : Odd d) (eq : ∀ x, dual (φ x) = d • x)
    (w : BitVec s.bits) :
    addOrderOf (Challenge.generator
      (transport (restrict B v.parameters.challenge) φ dual odd eq) w) = 2 ^ s.bits :=
  Challenge.order _ w

theorem Verified.count {T : Data} {B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))}
    (v : Verified s k c T B)
    (range : s.p ^ 2 * 2 + 1 < s.p * (2 ^ (k + 1)) ^ 2)
    (upper : (s.p + 1) ^ 2 < s.p * (2 ^ (k + 1)) ^ 2) :
    Nat.card (Points (0 : K s.p)) = (s.p + 1) ^ 2 := by
  apply maximal (Data.regular _) (Field.zero_count _) B _ range upper
  rw [v.parameters.factor]
  exact dvd_mul_left _ _

set_option exponentiation.threshold 4096 in
theorem LI.card : Nat.card (Points (0 : K levelI.p)) = (levelI.p + 1) ^ 2 :=
  LI.verified.count (by decide +kernel) (by decide +kernel)

set_option exponentiation.threshold 4096 in
theorem LIII.card : Nat.card (Points (0 : K levelIII.p)) = (levelIII.p + 1) ^ 2 :=
  LIII.verified.count (by decide +kernel) (by decide +kernel)

set_option exponentiation.threshold 4096 in
theorem LV.card : Nat.card (Points (0 : K levelV.p)) = (levelV.p + 1) ^ 2 :=
  LV.verified.count (by decide +kernel) (by decide +kernel)

end SQIsign.Base
