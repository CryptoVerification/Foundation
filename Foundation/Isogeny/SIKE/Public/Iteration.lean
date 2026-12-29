module

public import Foundation.Isogeny.SIKE.Public.Basis
public import Foundation.Isogeny.SIKE.Public.Table

/-!
# Modular public-point certificates

These calculations require only natural-number arithmetic. The refinements
prove that the same pair of field elements represents the corresponding
multiple in the affine group.
-/

@[expose] public section

open Isogeny

namespace SIKE.Public

open Isogeny.Modulus Pair

/-- X and Z components of the public homogeneous coordinate. -/
abbrev XZ := Pair × Pair

namespace XZ

variable (p : Nat)

/-- Interpret both homogeneous coordinates in the extension field. -/
def eval (a : XZ) : K p × K p := (read p a.1, read p a.2)

/-- Division-free double for an input on E₀. -/
def double (a : XZ) : XZ :=
  let x := sqr p a.1
  let z := sqr p a.2
  let c := mul p a.1 a.2
  (sqr p (sub p x z), mul p (times p 4 c) (add p (add p x (times p 6 c)) z))

/-- Division-free triple for an input on E₀. -/
def triple (a : XZ) : XZ :=
  let x := sqr p a.1
  let z := sqr p a.2
  let x4 := sqr p x
  let z4 := sqr p z
  let c := times p 24 (mul p a.1 a.2)
  let h := times p 6 (mul p x z)
  let u := sub p (sub p (sub p x4 (mul p c z)) h) (times p 3 z4)
  let v := sub p (add p (add p (times p 3 x4) (mul p c x)) h) z4
  (mul p a.1 (sqr p u), mul p a.2 (sqr p v))

/-- A step for one of the two public torsion factors. -/
def step (l : Nat) (a : XZ) : XZ := if l = 2 then double p a else triple p a

/-- Iteration from an affine abscissa. -/
def iterate (l : Nat) (x : Pair) : Nat → XZ
  | 0 => (x, (1, 0))
  | k + 1 => step p l (iterate l x k)

/-- A valid final point at infinity has nonzero X. -/
def infinity (a : XZ) : Bool := nz p a.1 && a.2 == (0, 0)

/-- Distinct finite abscissas at the penultimate step. -/
def separate (a b : XZ) : Bool :=
  nz p a.2 && nz p b.2 && nz p (sub p (mul p a.1 b.2) (mul p b.1 a.2))

/-- Check the final two layers for both generators. -/
def check (l k : Nat) (T : Table) : Bool :=
  let a := iterate p l T.x k
  let b := iterate p l T.y k
  separate p a b && infinity p (step p l a) && infinity p (step p l b)

variable [Modulus p]

theorem eval_double (a : XZ) : eval p (double p a) = dbl (eval p a) := by
  simp only [eval, double, dbl, read_sqr, read_sub, read_mul, read_times, read_add, Nat.cast_ofNat]
  congr 1
  ring

theorem eval_triple (a : XZ) : eval p (triple p a) = tpl (eval p a) := by
  simp only [eval, triple, tpl, read_sqr, read_sub, read_mul, read_times, read_add, Nat.cast_ofNat]
  congr 1 <;> ring

theorem represents (l : Nat) (hl : l = 2 ∨ l = 3) (x : Pair) (y : K p)
    (h : (curve (K p)).Nonsingular (read p x) y) (k : Nat) :
    Rep (l ^ k • WeierstrassCurve.Affine.Point.some _ _ h) (eval p (iterate p l x k)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, iterate, eval, Rep]
    dsimp only
    rw [read_nat, Nat.cast_one, mul_one]
  | succ k ih =>
    rw [pow_succ', mul_smul, iterate]
    rcases hl with rfl | rfl
    · rw [step, if_pos rfl, eval_double]
      exact Rep.double (odd p) ih
    · rw [step, if_neg (by decide : 3 ≠ 2), eval_triple]
      exact Rep.triple (odd p) ih

theorem at_infinity {a : XZ} {P : Points (K p)} (rep : Rep P (eval p a))
    (h : infinity p a = true) : P = 0 := by
  rw [infinity, Bool.and_eq_true, beq_iff_eq] at h
  apply rep.infinity (nonzero p h.1)
  change read p a.2 = 0
  rw [h.2, read_nat, Nat.cast_zero]

end XZ

open XZ

variable {p l k : Nat} [Modulus p] {T : Table}

theorem checked (h : T.Valid p) (hl : l = 2 ∨ l = 3) (ok : XZ.check p l k T = true) :
    l ^ (k + 1) • h.first = 0 ∧ l ^ (k + 1) • h.second = 0 ∧
    ∀ a b : Nat, a • h.first + b • h.second = 0 → l ^ (k + 1) ∣ a ∧ l ^ (k + 1) ∣ b := by
  simp only [XZ.check, XZ.separate, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := ok
  have r (i : Nat) := represents p l hl T.x _ h.left i
  have s (i : Nat) := represents p l hl T.y _ h.right i
  have hp : l ^ (k + 1) • h.first = 0 := at_infinity p (r _) d
  have hq : l ^ (k + 1) • h.second = 0 := at_infinity p (s _) e
  have ca := nonzero p a
  have cb := nonzero p b
  have cc := nonzero p c
  rw [read_sub, read_mul, read_mul, sub_ne_zero] at cc
  have n := (r k).distinct (s k) ca cb cc
  exact ⟨hp, hq,
    Torsion.independent hl k hp hq ((r k).finite ca) ((s k).finite cb) n.1 n.2⟩

/-- A checked table supplies both points and their independence proof to SIDH. -/
def basis (h : T.Valid p) (hl : l = 2 ∨ l = 3) (ok : XZ.check p l k T = true) :
    SIDH.Basis (Points (K p)) (l ^ (k + 1)) :=
  ⟨h.first, h.second, (checked h hl ok).1, (checked h hl ok).2.1, (checked h hl ok).2.2⟩

end SIKE.Public
