module

public import Foundation.Isogeny.SQIsign.Base.Check
public import Foundation.Isogeny.SQIsign.Hints.Ladder
public import Foundation.Isogeny.Torsion.Coordinates

/-!
# Certificates for the small odd part of the starting group

The ladder is evaluated on natural number pairs. Its invariant in the
affine point group lets a finite list of cross products certify that
the two cyclic subgroups have trivial intersection.
-/

@[expose] public section

namespace SQIsign.Base.Small

open Isogeny Isogeny.Modulus Isogeny.Pair Hints WeierstrassCurve.Affine

variable (p : Nat)

private def decode (r : Base.XZ) : Hints.XZ p := (read p r.1, read p r.2)

/-- Projective doubling on the starting curve. -/
def dbl (r : Base.XZ) : Base.XZ :=
  let x := sqr p (add p r.1 r.2)
  let z := sqr p (sub p r.1 r.2)
  let w := sub p x z
  (mul p x (times p 4 z), mul p (add p (times p 2 w) (times p 4 z)) w)

/-- Differential addition with fixed affine difference. -/
def plus (x : Pair) (r s : Base.XZ) : Base.XZ :=
  let u := mul p (add p r.1 r.2) (sub p s.1 s.2)
  let v := mul p (sub p r.1 r.2) (add p s.1 s.2)
  (sqr p (add p u v), mul p x (sqr p (sub p u v)))

/-- One step of the binary ladder. -/
def update (x : Pair) (b : Bool) (r : Base.XZ × Base.XZ) :=
  if b then (plus p x r.2 r.1, dbl p r.2) else (dbl p r.1, plus p x r.1 r.2)

/-- First output register of the ladder. -/
def multiple (x : Pair) (n : Nat) : Base.XZ :=
  (n.bits.foldr (update p x) (((1, 0), (0, 0)), (x, (1, 0)))).1

variable {p} [Modulus p]

private theorem agrees (x : Pair) (n : Nat) :
    decode p (multiple p x n) = ladder (2, 4) (read p x, 1) n := by
  let convert (r : Base.XZ × Base.XZ) := (decode p r.1, decode p r.2)
  have h (bs : List Bool) :
      convert (bs.foldr (update p x) (((1, 0), (0, 0)), (x, (1, 0)))) =
        bs.foldr (step (2, 4) (read p x, 1)) ((1, 0), (read p x, 1)) := by
    induction bs with
    | nil => simp [convert, decode, read_nat]
    | cons b bs ih =>
      rw [List.foldr_cons, List.foldr_cons, ← ih]
      generalize bs.foldr _ _ = r
      cases b <;>
        simp [convert, update, step, decode, dbl, plus, xADD, xDBL, read_mul,
          read_add, read_sqr, read_sub, read_times, mul_comm]
  exact congrArg Prod.fst (h n.bits)

private theorem represents {x : Pair} {y : K p} (h : (curve 0).Nonsingular (read p x) y)
    (nz : Pair.nz p x) (n : Nat) :
    Rep (n • Point.some _ _ h) (decode p (multiple p x n)) := by
  rw [agrees]
  exact ladder_correct (P := Point.some _ _ h) (U := (read p x, 1)) (M := (2, 4))
    (Data.regular p) (by simpa using unscaled (0 : K p))
    ⟨one_ne_zero, (mul_one _).symm⟩ (nonzero p nz) n

/-- A nonzero cross product separates projective points. -/
def disjoint (p : Nat) (r s : Base.XZ) : Bool :=
  nz p (sub p (mul p r.1 s.2) (mul p s.1 r.2))

private theorem separate {P Q : Points (0 : K p)} {r s : Base.XZ}
    (a : Rep P (decode p r)) (b : Rep Q (decode p s)) (h : disjoint p r s) :
    P + Q ≠ 0 := by
  intro e
  have ne := nonzero p h
  rw [read_sub, read_mul, read_mul] at ne
  apply ne
  rw [sub_eq_zero]
  rw [eq_neg_of_add_eq_zero_left e] at a
  by_cases z : Q = 0
  · simp only [Rep, z, neg_zero, if_true, decode] at a b
    rw [a.2, b.2, mul_zero, mul_zero]
  · simp only [Rep, neg_eq_zero, if_neg z, X_neg, Hints.Represents, decode] at a b
    rw [a.2, b.2, mul_right_comm]

/-- Two affine points with their ordinates. -/
structure Witness where
  /-- First point. -/
  first : Pair × Pair
  /-- Second point. -/
  second : Pair × Pair

/-- Check curve membership, nonzero abscissa and annihilation. -/
def valid (p n : Nat) (r : Pair × Pair) :=
  Data.onCurve p r.1 r.2 && nz p r.1 && ((multiple p r.1 n).2 == (0, 0))

/-- Check all residues except the identically zero pair. -/
def check (p n : Nat) (w : Witness) :=
  valid p n w.first && valid p n w.second &&
    (List.range n).all fun a => (List.range n).all fun b =>
      (a == 0 && b == 0) ||
        disjoint p (multiple p w.first.1 a) (multiple p w.second.1 b)

private theorem killed {n : Nat} {r : Pair × Pair} (h : valid p n r) :
    ∃ P : Points (0 : K p), n • P = 0 ∧ ∀ a, Rep (a • P) (decode p (multiple p r.1 a)) := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  have rep := represents (Data.on_curve h.1.1) h.1.2
  refine ⟨_, ?_, rep⟩
  by_contra hn
  have nz := ((rep n).finite hn).1
  simp [decode, h.2, read_nat] at nz

/-- The certificate proves linear independence over all natural coefficients. -/
theorem sound {n : Nat} [NeZero n] {w : Witness} (h : check p n w) :
    Nonempty (SIDH.Basis (Points (0 : K p)) n) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨P, hp, a⟩ := killed h.1.1
  obtain ⟨Q, hq, b⟩ := killed h.1.2
  refine ⟨P, Q, hp, hq, ?_⟩
  intro i j e
  have test := h.2 _ (Nat.mod_lt i (NeZero.pos n)) _ (Nat.mod_lt j (NeZero.pos n))
  rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at test
  rcases test with ok | bad
  · simpa only [Nat.dvd_iff_mod_eq_zero] using ok
  rw [← Torsion.reduce_scalar hp i, ← Torsion.reduce_scalar hq j] at e
  exact (separate (a _) (b _) bad e).elim

end SQIsign.Base.Small
