module

public import Foundation.Isogeny.GAHDH.Double
public import Foundation.Isogeny.CSIDH.Action

/-!
# Active security of hashed Diffie–Hellman on a fixed roster

The bound applies to all honest pairs at once. In particular there is no
assumption of independence of their shared values. Each pair requires one
double-sided strong group action Diffie–Hellman assumption.
-/

@[expose] public section

namespace GAHDH

open Isogeny.Hashed Foundation.Probability
open scoped Classical ENNReal
noncomputable section

section Fixed

variable {Id H C G X W S : Type} [LinearOrder Id] [CommGroup G] [MulAction G X]
  {b q : Nat} (ρ : Roster H C Id)

/-- Directly walk from the peer's public curve using a signed CSIDH vector. -/
theorem walk_eq {d l : Nat} (P : CSIDH.Action G X d) (hash : Input Id X → BitVec b)
    (i j : Id) (a : CSIDH.Secret d l) (peer : X) :
    hash (header i j (P.key a) peer, P.walk a peer) =
    derive P.base hash i j (CSIDH.classOf P.prime a) peer := by
  rw [derive, CSIDH.Action.key, CSIDH.Action.walk_eq, CSIDH.Action.walk_eq]

/-- Sum a uniform estimate over the ordered representatives of honest pairs. -/
theorem roster_le [Fintype H] {δ : ℝ≥0∞} (v : Pair ρ → ℝ≥0∞) (h : ∀ p, v p ≤ δ) :
    ∑ p, v p ≤ (((Fintype.card H) ^ 2 : Nat) : ℝ≥0∞) * δ := by
  have card : Fintype.card (Pair ρ) ≤ Fintype.card H ^ 2 := by
    rw [sq, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  apply (Finset.sum_le_sum (s := Finset.univ) (fun p _ => h p)).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_left (Nat.cast_le.mpr card) _

variable [Fintype S] [Nonempty S] [Fintype X] [Fintype Id] [Fintype W] [Fintype H]
    [Fintype C] (x : X) (key : S → G) (A : Attack ρ X W b q)

/-- A per-pair bound gives a simultaneous bound over polynomial-sized rosters. -/
theorem multi {δ : ℝ≥0∞} (h : ∀ p, success ρ x key p (pair ρ x key A p) ≤ δ) :
    (game ρ x key A).visits ≤ ((q + 1 : Nat) : ℝ≥0∞) *
      (((Fintype.card H) ^ 2 : Nat) : ℝ≥0∞) * δ := by
  rw [reduction, mul_assoc]
  apply mul_le_mul_right
  exact roster_le ρ _ h

/-- Quantitative key indistinguishability with arbitrary corrupt public keys. -/
theorem bound (m : Nat) (hm : 0 < m) (ε : ℝ≥0∞)
    (small : ((2 * q : Nat) : ℝ≥0∞) ≤ m * ε) :
    let w := ((q + 1 : Nat) : ℝ≥0∞) *
      ∑ p : Pair ρ, success ρ x key p (pair ρ x key A p)
    (game ρ x key A).advantage ≤ ε + ((m + 2 * q : Nat) : ℝ≥0∞) * (w + w) := by
  have h := (game ρ x key A).estimate.bound m hm ε small
  rwa [reduction] at h

end Fixed

section Family

variable {Id H C G X W S : Nat → Type} [∀ n, LinearOrder (Id n)]
  [∀ n, CommGroup (G n)] [∀ n, MulAction (G n) (X n)]
  [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, Fintype (H n)] [∀ n, Fintype (C n)]
  [∀ n, Fintype (X n)] [∀ n, Fintype (Id n)] [∀ n, Fintype (W n)]
  {b q : Nat → Nat} (ρ : ∀ n, Roster (H n) (C n) (Id n))
  (x : ∀ n, X n) (key : ∀ n, S n → G n)

/-- Uniform upper bound on every admissible two-user experiment. -/
def Strong (admit : ∀ n, Double (Id n) (X n) → Prop) (δ : Nat → ℝ≥0∞) : Prop :=
  ∀ n p B, admit n B → success (ρ n) (x n) (key n) p B ≤ δ n

/-- Simultaneous security with polynomially many honest users and hash queries. -/
theorem secure (A : ∀ n, Attack (ρ n) (X n) (W n) (b n) (q n))
    (queries : PolynomiallyBounded q)
    (users : PolynomiallyBounded (fun n => Fintype.card (H n)))
    {admit : ∀ n, Double (Id n) (X n) → Prop} {δ : Nat → ℝ≥0∞}
    (hard : Strong ρ x key admit δ) (rare : Negligible δ)
    (closed : ∀ n p, admit n (pair (ρ n) (x n) (key n) (A n) p)) :
    Negligible (fun n => (game (ρ n) (x n) (key n) (A n)).advantage) := by
  apply Isogeny.Hashed.secure (fun n => (game (ρ n) (x n) (key n) (A n)).estimate) queries
  refine Negligible.mono ?_ (rare.mul_polynomial ((queries.add (.const 1)).mul (users.pow 2)))
  intro n
  rw [Nat.cast_mul]
  exact multi _ _ _ _ (fun p => hard n p _ (closed n p))

end Family
end
end GAHDH
