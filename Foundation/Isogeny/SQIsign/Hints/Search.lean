module

public import Foundation.Isogeny.SQIsign.Hints.Curve
public import Foundation.Isogeny.SQIsign.Wire.Fields
import Mathlib.Tactic.FieldSimp

/-!
# TorsionBasisToHint and TorsionBasisFromHint, candidate selection

The search is independent of the requested precision. It stops after a
complete pass over the nonzero residues. The value zero in the wire
format triggers exactly the same search in the verifier.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus

variable {p : Nat} [m : Modulus p]

/-- Base-field residuosity, including zero. -/
def square (x : ZMod p) : Bool := x == 0 || x ^ (p / 2) == 1

theorem square_correct (x : ZMod p) : square x = true ↔ IsSquare x := by
  by_cases h : x = 0
  · simp [h, square]
  have odd : ringChar (ZMod p) ≠ 2 := by
    rw [ringChar.eq _ p]
    have := m.residue
    omega
  simp [square, h, FiniteField.isSquare_iff odd h]

/-- Quadratic residuosity in the extension, Algorithm 4.34. -/
def flag (z : K p) : Bool := square (norm z)

theorem flag_correct (z : K p) : flag z = true ↔ IsSquare z := by
  rw [flag, square_correct, square_iff]

/-- Either line 8 or line 15 of Algorithm 4.94. -/
def candidate (A : K p) (b : Bool) (h : Nat) : K p × K p :=
  if b then (-A, ⟨1, h⟩) else (base h * A, 1)

/-- Line 17, also used at line 10 of Algorithm 4.95. -/
def partner (A : K p) (P : K p × K p) : K p × K p := (-(P.1 + A * P.2), P.2)

/-- Normalize a finite representative. -/
def affine (P : K p × K p) := P.1 / P.2

theorem denominator (A : K p) (b : Bool) (h : Nat) : (candidate A b h).2 ≠ 0 := by
  cases b
  · exact one_ne_zero
  · intro e
    exact one_ne_zero (congrArg QuadraticAlgebra.re e : (1 : ZMod p) = 0)

theorem normalize {P : K p × K p} (h : P.2 ≠ 0) : Represents P (affine P) :=
  ⟨h, (div_mul_cancel₀ _ h).symm⟩

theorem partner_rep {A x : K p} {P : K p × K p} (h : Represents P x) :
    Represents (partner A P) (-x - A) := by
  refine ⟨h.1, ?_⟩
  simp only [partner, h.2]
  ring

/-- Affine x-coordinate at counter h. -/
def first (A : K p) (h : Nat) := affine (candidate A (flag A) h)

/-- The square-branch norm test followed by the point test. -/
def accepts (A : K p) (h : Nat) : Bool :=
  (!flag A || !square (1 + (h : ZMod p) ^ 2)) && flag (rhs A (first A h))

/-- Bounded representation of the nested repeat loops, evaluated in counter order. -/
def scan (A : K p) (h : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if accepts A h then some h else scan A (h + 1) n

/-- Search starting from one, before a residue can repeat. -/
def search (A : K p) := scan A 1 (p - 1)

variable {A : K p} {h k n : Nat}

theorem scan_some (e : scan A h n = some k) :
    h ≤ k ∧ k < h + n ∧ accepts A k = true ∧ ∀ i, h ≤ i → i < k → accepts A i = false := by
  induction n generalizing h with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at e
    split at e
    · cases e
      exact ⟨le_rfl, by omega, by assumption, fun _ _ _ => by omega⟩
    · rename_i reject
      obtain ⟨l, u, ok, min⟩ := ih e
      refine ⟨by omega, by omega, ok, ?_⟩
      intro i lo hi
      by_cases eq : i = h
      · exact eq.symm ▸ Bool.eq_false_iff.mpr reject
      exact min i (by omega) hi

theorem scan_none (e : scan A h n = none) :
    ∀ i, h ≤ i → i < h + n → accepts A i = false := by
  induction n generalizing h with
  | zero => intro i l u; omega
  | succ n ih =>
    rw [scan] at e
    split at e
    · contradiction
    · rename_i reject
      intro i lo hi
      by_cases eq : i = h
      · exact eq.symm ▸ Bool.eq_false_iff.mpr reject
      exact ih e i (by omega) (by omega)

theorem minimal (e : search A = some h) :
    0 < h ∧ h < p ∧ accepts A h = true ∧ ∀ i, 0 < i → i < h → accepts A i = false := by
  have := m.prime.pos
  obtain ⟨l, u, ok, min⟩ := scan_some e
  exact ⟨l, by omega, ok, min⟩

theorem found (l : 0 < k) (u : k < p) (ok : accepts A k = true) :
    ∃ h, search A = some h := by
  cases e : search A with
  | none =>
    have f := scan_none e k l (by omega)
    rw [ok] at f
    contradiction
  | some h => exact ⟨h, rfl⟩

/-- Lines 27–30. The overflowing counter is replaced by the zero sentinel. -/
def issue (b : Bool) (k : Nat) : Wire.Hint :=
  if h : k < 128 then (b, ⟨k, h⟩) else (false, 0)

theorem byte (b : Bool) (k : Nat) :
    (Wire.hintValue (issue b k)).val = if k < 128 then 2 * k + b.toNat else 0 := by
  by_cases h : k < 128 <;> simp [issue, h, Wire.hintValue, Nat.add_comm]

/-- Lines 1–9. A zero byte requests a fresh search, all others take the direct path. -/
def recover (A : K p) (hint : Wire.Hint) : Option (K p × K p) :=
  if Wire.hintValue hint = 0 then
    (search A).map (candidate A (flag A))
  else some (candidate A hint.1 hint.2.val)

theorem recover_issue (e : search A = some h) :
    recover A (issue (flag A) h) = some (candidate A (flag A) h) := by
  rw [recover]
  split
  · rw [e]; rfl
  · rename_i ne
    have bound : h < 128 := by
      by_contra bad
      exact ne (Fin.ext (by rw [byte, if_neg bad]; rfl))
    rw [issue, dif_pos bound]

theorem recover_wire (e : search A = some h) :
    (Wire.hint.decode (Wire.hint.write (issue (flag A) h))).bind (recover A) =
      some (candidate A (flag A) h) := by
  rw [Wire.Codec.roundtrip, Option.bind_some, recover_issue e]

theorem base_square (c : ZMod p) : IsSquare (base c) := by
  rw [square_iff, norm, base, QuadraticAlgebra.algebraMap_eq]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  exact IsSquare.sq _

theorem neg_one : IsSquare (-1 : K p) := by
  simpa [base] using base_square (-1 : ZMod p)

theorem imaginary_square (c : ZMod p) : IsSquare (⟨0, c⟩ : K p) := by
  rw [square_iff, norm]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
  exact IsSquare.sq _

theorem point_test (e : search A = some h) : IsSquare (rhs A (first A h)) := by
  have a := (minimal e).2.2.1
  rw [accepts, Bool.and_eq_true] at a
  exact (flag_correct _).mp a.2

theorem counter_ne (e : search A = some h) : (h : ZMod p) ≠ 0 := by
  obtain ⟨l, u, _⟩ := minimal e
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt l u

/-- Both branches produce a nonsquare abscissa. -/
theorem nonsquare (ha : A ≠ 0) (e : search A = some h) : ¬ IsSquare (first A h) := by
  unfold first affine candidate
  split
  · rename_i f
    have a := (minimal e).2.2.1
    have bad : ¬ IsSquare (1 + (h : ZMod p) ^ 2) := by
      simp [accepts, f] at a
      exact fun h => Bool.eq_false_iff.mp a.1 ((square_correct _).mpr h)
    let z : K p := ⟨1, h⟩
    have hz : z ≠ 0 := denominator A true h
    intro hx
    have hx' : IsSquare (-A / z) := hx
    have n : IsSquare (-A) := by simpa using neg_one.mul ((flag_correct _).mp f)
    have hn := n.div hx'
    rw [div_div_cancel₀ (neg_ne_zero.mpr ha), square_iff, norm] at hn
    exact bad (by simpa [z] using hn)
  · rename_i f
    intro hx
    simp only [div_one] at hx
    have hn := hx.div (base_square (h : ZMod p))
    rw [mul_div_cancel_left₀ _ (base_ne (counter_ne e))] at hn
    exact f ((flag_correct A).mpr hn)

/-- Candidate ratios depend on the counter alone, even if the supplied
flag is unrelated to the coefficient's residuosity. -/
theorem candidate_ratio (A : K p) (b : Bool) (h : Nat) (ne : b = false → (h : ZMod p) ≠ 0) :
    let x := affine (candidate A b h)
    ∃ c : K p, -x - A = c ^ 2 * x := by
  dsimp only [affine, candidate]
  split
  · let z : K p := ⟨1, h⟩
    obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq _).mp (imaginary_square (h : ZMod p))
    have hz : z ≠ 0 := denominator A true h
    have he : z = 1 + c ^ 2 := by
      rw [← hc]
      ext <;> simp [z] <;> rfl
    refine ⟨c, ?_⟩
    change -(-A / z) - A = c ^ 2 * (-A / z)
    field_simp
    rw [he]
    ring
  · let u := base (h : ZMod p)
    have hu : u ≠ 0 := base_ne (ne (Bool.eq_false_iff.mpr (by assumption)))
    have hs : IsSquare ((-u - 1) / u) := by
      have hs := base_square ((-(h : ZMod p) - 1) / (h : ZMod p))
      rw [base, map_div₀, map_sub, map_neg, map_one] at hs
      exact hs
    obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq _).mp hs
    refine ⟨c, ?_⟩
    change -(u * A / 1) - A = c ^ 2 * (u * A / 1)
    rw [← hc, div_one, ← mul_assoc, div_mul_cancel₀ _ hu]
    ring

/-- The two candidate abscissas differ by a square factor. -/
theorem ratio (e : search A = some h) :
    ∃ c : K p, -first A h - A = c ^ 2 * first A h :=
  candidate_ratio A _ h fun _ => counter_ne e

theorem partner_rhs {x c : K p} (hc : -x - A = c ^ 2 * x) :
    rhs A (-x - A) = c ^ 2 * rhs A x := by
  rw [rhs, rhs, show (-x - A) ^ 2 + A * (-x - A) + 1 = x ^ 2 + A * x + 1 by ring,
    hc, mul_assoc]

theorem partner_test (e : search A = some h) : IsSquare (rhs A (-first A h - A)) := by
  obtain ⟨c, hc⟩ := ratio e
  rw [partner_rhs hc]
  exact (IsSquare.sq _).mul (point_test e)

/-- The candidate pair lies on a common twist, before the cofactor ladders. -/
def SameTwist (A x y : K p) : Prop :=
  ∃ B : K p, B ≠ 0 ∧ IsSquare (B * rhs A x) ∧ IsSquare (B * rhs A y)

theorem candidate_twist (A : K p) (b : Bool) (h : Nat) :
    let x := affine (candidate A b h)
    SameTwist A x (-x - A) := by
  intro x
  by_cases hx : rhs A x = 0
  · by_cases hy : rhs A (-x - A) = 0
    · exact ⟨1, one_ne_zero, by simp [hx], by simp [hy]⟩
    · exact ⟨_, hy, by simp [hx], ⟨_, rfl⟩⟩
  have ne : b = false → (h : ZMod p) ≠ 0 := by
    rintro rfl e
    apply hx
    simp [x, affine, candidate, e, base, rhs]
  obtain ⟨c, hc⟩ := candidate_ratio A b h ne
  refine ⟨_, hx, ⟨_, rfl⟩, (isSquare_iff_exists_sq _).mpr ⟨c * rhs A x, ?_⟩⟩
  rw [partner_rhs (x := x) hc]
  ring

/-- Every successfully parsed candidate, including both branches of the
sentinel, has a common twist. This alone does not check the required orders. -/
theorem recover_twist {v : Wire.Hint} {P : K p × K p} (e : recover A v = some P) :
    SameTwist A (affine P) (affine (partner A P)) := by
  have aux (b : Bool) (h : Nat) :
      SameTwist A (affine (candidate A b h)) (affine (partner A (candidate A b h))) := by
    have rep := partner_rep (A := A) (normalize (denominator A b h))
    have eq : affine (partner A (candidate A b h)) = -affine (candidate A b h) - A :=
      (div_eq_iff rep.1).mpr rep.2
    rw [eq]
    exact candidate_twist A b h
  rw [recover] at e
  split at e
  · obtain ⟨h, _, rfl⟩ := Option.map_eq_some_iff.mp e
    exact aux _ _
  · cases e
    exact aux _ _

end SQIsign.Hints
