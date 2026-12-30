module

public import Foundation.Isogeny.CSIDH.Ideals
import Mathlib.Tactic.Ring

/-!
# Gaussian orientations of conductor ℓⁿ

The imaginary coordinate describes the subring and its conductor explicitly.
The terminal group uses invertible ideals of that subring.
-/

@[expose] public section

namespace OSIDH.Gaussian

/-- The maximal Gaussian order. -/
abbrev Integers := CSIDH.Order 1

/-- The order of conductor f. -/
abbrev Order (f : ℕ) := CSIDH.Order (f ^ 2)

/-- Its group of invertible ideal classes. -/
abbrev Group (f : ℕ) [NeZero f] := ClassGroup (Order f)

/-- Send the generator of square −f² to f times the Gaussian imaginary unit. -/
def embed (f : ℕ) : Order f →+* Integers where
  toFun x := ⟨x.re, (f : ℤ) * x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp [mul_add]
  map_mul' x y := by ext <;> simp <;> ring

theorem injective (f : ℕ) [NeZero f] : Function.Injective (embed f) := by
  intro x y h
  apply Zsqrtd.ext
  · have hr := congrArg Zsqrtd.re h; exact hr
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne f) : (f : ℤ) ≠ 0)
    (congrArg Zsqrtd.im h)

theorem member (f : ℕ) (x : Integers) :
    x ∈ (embed f).range ↔ (f : ℤ) ∣ x.im := by
  rw [RingHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z.im, rfl⟩
  · rintro ⟨b, h⟩
    exact ⟨⟨x.re, b⟩, Zsqrtd.ext rfl h.symm⟩

/-- The conductor consists exactly of the Gaussian multiples of f. -/
theorem conductor (f : ℕ) (x : Integers) :
    (∀ z : Integers, x * z ∈ (embed f).range) ↔ (f : Integers) ∣ x := by
  simp only [member, Zsqrtd.im_mul]
  constructor
  · intro h
    have hr : (f : ℤ) ∣ x.re := by simpa using h Zsqrtd.sqrtd
    have hi : (f : ℤ) ∣ x.im := by simpa using h 1
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := hi
    exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩
  · rintro ⟨y, rfl⟩ z
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
      mul_zero, zero_mul, add_zero]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

/-- Each descending step strictly changes the orientation order. -/
theorem descends {l : ℕ} (prime : l.Prime) (n : ℕ) :
    (embed (l ^ (n + 1))).range < (embed (l ^ n)).range := by
  apply lt_of_le_not_ge
  · intro x h
    rw [member] at h ⊢
    exact (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow l (Nat.le_succ n))).trans h
  · intro bad
    let x : Integers := ⟨0, l ^ n⟩
    have y : x ∈ (embed (l ^ n)).range := (member _ _).mpr (by simp [x])
    have t := (member _ _).mp (bad y)
    have h : l ^ (n + 1) ∣ l ^ n := Int.natCast_dvd_natCast.mp (by simpa [x] using t)
    exact Nat.not_dvd_of_pos_of_lt (pow_pos prime.pos _)
      (Nat.pow_lt_pow_right prime.one_lt (Nat.lt_succ_self n)) h

end OSIDH.Gaussian
