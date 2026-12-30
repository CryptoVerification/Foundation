module

public import Foundation.Isogeny.GAHEG
public import Foundation.Isogeny.CSIDH

/-!
# CSIDH-ECIES-KEM on the Montgomery coefficient space

The wire experiment receives field elements, including invalid ones. A
canonical decoder and a challenge exclusion are applied before walking.
All secret sampling here is directly on signed exponent vectors.
-/

@[expose] public section

namespace ECIES

open Isogeny.Hashed Foundation.Probability FiatShamir CSIDH
open scoped Classical ENNReal
noncomputable section

variable {G X Y W : Type} [CommGroup G] [MulAction G X] {d m b q : Nat}
  (P : Action G X d) (C : Codec X Y)

/-- Honest ciphertext and the derived key. -/
def encaps (hash : X × X → BitVec b) (pk : X) (r : Secret d m) : Y × BitVec b :=
  (C.encode (P.key r), hash (P.key r, P.walk r pk))

/-- Validate a field element before applying the secret walk. -/
def decaps (hash : X × X → BitVec b) (g : Secret d m) (y : Y) :=
  (C.decode y).map fun t => hash (t, P.walk g t)

theorem correct (hash : X × X → BitVec b) (g r : Secret d m) :
    decaps P C hash g (encaps P C hash (P.key g) r).1 =
      some (encaps P C hash (P.key g) r).2 := by
  simp [encaps, decaps, C.complete, P.agreement g r]

theorem invalid (hash : X × X → BitVec b) (g : Secret d m) (y : Y) :
    decaps P C hash g y = none ↔ y ∉ Set.range C.encode := by
  rw [← CSIDH.reject P C g]
  unfold decaps derive
  cases C.decode y <;> simp

/-- Deny the challenge ciphertext, then validate the supplied coefficient. -/
def allowed (ct : X) (y : Y) := if y = C.encode ct then none else C.decode y

theorem distinct (ct : X) (y : Y) : allowed C ct y ≠ some ct := by
  unfold allowed
  split
  · simp
  next h => exact fun e => h (C.sound _ _ e).symm

/-- Oracle addresses computed directly by the scheme. -/
def locations (g r : Secret d m) : Locations (X × X) Unit Y where
  test := ⟨fun _ => (P.key r, P.walk r (P.key g)), fun _ _ _ => Subsingleton.elim _ _⟩
  lookup y := (allowed C (P.key r) y).map fun t => (t, P.walk g t)
  disjoint y _ e := by
    obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp e
    exact distinct C (P.key r) y (ht.trans (congrArg some (congrArg Prod.fst h)))

theorem answer (hash : X × X → BitVec b) (g r : Secret d m) (y : Y) :
    (locations P C g r).respond hash y =
      if y = C.encode (P.key r) then none else decaps P C hash g y := by
  by_cases e : y = C.encode (P.key r) <;>
    simp [Locations.respond, locations, allowed, decaps, e, Function.comp_def]

theorem challenge (hash : X × X → BitVec b) (g r : Secret d m) :
    hash ((locations P C g r).test ()) = (encaps P C hash (P.key g) r).2 := rfl

/-- Canonical decoding makes the decision simulation exact on all wire inputs. -/
theorem exact_routing (g r : Secret d m) :
    (Routing.mk (GAHEG.routing (P.key r) (GAHEG.check (classOf P.prime g))).select
      (allowed C (P.key r))).Exact (locations P C g r) (GAHEG.rows (classOf P.prime g)) where
  select := (GAHEG.exact_routing (classOf P.prime g) (P.key r)).select
  lookup y := by
    change (allowed C (P.key r) y).map (fun t => (t, P.walk g t)) =
      (allowed C (P.key r) y).map (GAHEG.rows (classOf P.prime g))
    simp_rw [Action.walk_eq P g]
    rfl

variable [Fintype X] [Fintype W]

/-- Attack interface on publicly encoded curves. -/
abbrev Attack (X Y W : Type) [Fintype X] [Fintype W] (b q : Nat) :=
  Y → Y → Adversary (X × X) Unit Y W b q

variable (m : Nat) (A : Attack X Y W b q)

/-- Independent uniform vectors at both endpoints. -/
def game : Game (Secret d m × Secret d m) (X × X) Unit Y W b q where
  sample := uniform _
  addresses z := locations P C z.1 z.2
  publicCode z := A (C.encode (P.key z.1)) (C.encode (P.key z.2))

/-- The simulator receives public curves and a decision predicate. -/
def measured : GAHEG.Search X := fun pk ct valid =>
  (Routing.mk (GAHEG.routing ct valid).select (allowed C ct)).sample
    (A (C.encode pk) (C.encode ct))

theorem visits : (game P C m A).visits = ((q + 1 : Nat) : ℝ≥0∞) *
    GAHEG.success P.base (classes P m) (classes P m) (measured C A) := by
  simp only [Game.visits, game, ← uniform_pair, classes, GAHEG.success, PMF.map, mean_bind,
    Function.comp_apply, mean_pure, QROM.scale]
  apply congrArg (mean _)
  funext g
  apply congrArg (mean _)
  funext r
  have h := (exact_routing P C g r).visits (A (C.encode (P.key g)) (C.encode (P.key r)))
  rw [Fintype.sum_unique] at h
  apply h.trans
  rw [show (locations P C g r).test default = (P.key r, P.walk r (P.key g)) from rfl,
    P.agreement r g]
  simp only [Action.key, Action.walk_eq, measured]

/-- Finite active security for signed vectors, with invalid inputs in the game. -/
theorem bound (n : Nat) (hn : 0 < n) (ε : ℝ≥0∞)
    (small : ((2 * q : Nat) : ℝ≥0∞) ≤ n * ε) :
    let w := ((q + 1 : Nat) : ℝ≥0∞) *
      GAHEG.success P.base (classes P m) (classes P m) (measured C A)
    (game P C m A).advantage ≤ ε + ((n + 2 * q : Nat) : ℝ≥0∞) * (w + w) := by
  have h := (game P C m A).estimate.bound n hn ε small
  rwa [visits] at h

end
section Montgomery

open CSIDH
open scoped ENNReal

variable {W : Type} [Fintype W] {b q : Nat} (T : Correspondence Level512.params)

/-- On CSIDH-512 the honest KEM uses 74 coordinates, each in the range −5 to 5. -/
theorem level512 (A : Attack Level512.params.Curve (ZMod Level512.p) W b q)
    (n : Nat) (hn : 0 < n) (ε : ℝ≥0∞) (small : ((2 * q : Nat) : ℝ≥0∞) ≤ n * ε) :
    letI := T.act
    let μ := classes T.walk Level512.params.m
    let w := ((q + 1 : Nat) : ℝ≥0∞) *
      GAHEG.success Level512.params.base μ μ (measured Level512.params.codec A)
    (game T.walk Level512.params.codec Level512.params.m A).advantage ≤
      ε + ((n + 2 * q : Nat) : ℝ≥0∞) * (w + w) := by
  let _ := T.act
  exact bound T.walk Level512.params.codec _ A n hn ε small

/-- Asymptotic active security with validation on the entire coefficient field. -/
theorem secure {V : Nat → Type} [∀ n, Fintype (V n)] {width queries : Nat → Nat}
    (P : Nat → Parameters) (T : ∀ n, Correspondence (P n))
    (A : ∀ n, Attack (P n).Curve (ZMod (P n).p) (V n) (width n) (queries n))
    (poly : PolynomiallyBounded queries)
    (rare : Negligible (fun n =>
      letI := (T n).act
      let μ := classes (T n).walk (P n).m
      GAHEG.success (P n).base μ μ (measured (P n).codec (A n)))) :
    Negligible (fun n =>
      letI := (T n).act
      (game (T n).walk (P n).codec (P n).m (A n)).advantage) := by
  let _ : ∀ n, MulAction (P n).Group (P n).Curve := fun n => (T n).act
  apply Isogeny.Hashed.secure
    (fun n => (game (T n).walk (P n).codec (P n).m (A n)).estimate) poly
  refine Negligible.mono ?_ (rare.mul_polynomial (poly.add (.const 1)))
  intro n
  exact (visits (T n).walk (P n).codec (P n).m (A n)).le

end Montgomery
end ECIES
