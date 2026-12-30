module

public import Foundation.Isogeny.CSIDH.Primality
public import Foundation.Isogeny.CSIDH.Ideals
public import Foundation.Isogeny.CSIDH.Security

/-!
# CSIDH-512 public parameters

The public modulus and the 74 split degrees are certified using kernel reduction.
The primality proof uses a quadratic-algebra witness, without a primality axiom.
-/

@[expose] public section

namespace CSIDH

/-- Public parameters, independent of the implementation of curve arithmetic. -/
structure Parameters where
  /-- Public characteristic. -/
  p : ℕ
  /-- Split degrees in public-key generation order. -/
  degrees : List ℕ
  /-- Coordinate radius. -/
  m : ℕ
  /-- Prime-field certificate. -/
  prime : p.Prime
  /-- Complete factorization. -/
  factors : p + 1 = 4 * degrees.prod
  /-- Odd prime degrees. -/
  valid : ∀ l ∈ degrees, l.Prime ∧ Odd l
  /-- Degrees are not repeated. -/
  distinct : degrees.Nodup

instance (P : Parameters) : NeZero P.p := ⟨P.prime.ne_zero⟩

namespace Parameters

variable (P : Parameters)

theorem odd (i : Fin P.degrees.length) : Odd (P.degrees.get i) :=
  (P.valid _ (P.degrees.get_mem i)).2

theorem factor (i : Fin P.degrees.length) : P.degrees.get i ∣ P.p + 1 := by
  rw [P.factors]
  exact dvd_mul_of_dvd_right (List.dvd_prod (P.degrees.get_mem i)) _

/-- The group of invertible ideal classes of the specific order. -/
abbrev Group := ClassGroup (Order P.p)

/-- The public tuple of ideal classes for key generation. -/
noncomputable def generators (i : Fin P.degrees.length) : P.Group :=
  forward (P.odd i) (P.factor i)

/-- One primitive in each direction, specified using the two integral ideals. -/
noncomputable def action {X : Type} [MulAction P.Group X] (x : X)
    (f g : Fin P.degrees.length → X → X)
    (hf : ∀ i y, f i y = forward (P.odd i) (P.factor i) • y)
    (hg : ∀ i y, g i y = backward (P.odd i) (P.factor i) • y) :
    Action P.Group X P.degrees.length where
  base := x
  prime := P.generators
  forward := f
  backward := g
  positive := hf
  negative := fun i y => by rw [hg, inverse]; rfl

end Parameters

namespace Level512

/-- The odd primes through 373 and the degree 587. -/
def degrees : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 587]

/-- The CSIDH-512 field modulus. -/
def p : ℕ := 4 * degrees.prod - 1

theorem size : 2 ^ 510 < p ∧ p < 2 ^ 511 ∧ p % 8 = 3 := by decide +kernel

theorem factors : p + 1 = 4 * degrees.prod := by decide +kernel

theorem valid (l : ℕ) (h : l ∈ degrees) : l.Prime ∧ Odd l := by
  have check : degrees.all (fun a => decide (a.Prime ∧ a % 2 = 1)) = true := by decide +kernel
  exact (and_congr_right fun _ => Nat.odd_iff).mpr
    (of_decide_eq_true (List.all_eq_true.mp check l h))

private theorem complete (l : ℕ) (pr : l.Prime) (div : l ∣ p + 1) : l ∈ 2 :: degrees := by
  rw [factors] at div
  rcases pr.dvd_mul.mp div with hl | hl
  · have h : l ∣ 2 := pr.dvd_of_dvd_pow (m := 2) (n := 2) hl
    exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
  · obtain ⟨a, ha, hla⟩ := (Prime.dvd_prod_iff pr.prime).mp hl
    rw [(Nat.prime_dvd_prime_iff_eq pr (valid a ha).1).mp hla]
    exact List.mem_cons_of_mem _ ha

/-- Coordinates of (17+i)/(17−i) in the certificate algebra. -/
def witness : ℕ × ℕ :=
  let t := (p + 1) / 145
  ((144 * t) % p, (17 * t) % p)

set_option maxRecDepth 10000 in
/-- Kernel-checked primality of the CSIDH-512 characteristic. -/
theorem prime : p.Prime := by
  apply Certificate.prime 1 512 witness (2 :: degrees) _ _ _ complete
  all_goals decide +kernel

/-- The original radius-five secret box. -/
def params : Parameters where
  p := p
  degrees := degrees
  m := 5
  prime := prime
  factors := factors
  valid := valid
  distinct := by decide +kernel

/-- This is the number of private vectors, independent of collisions of classes. -/
theorem vectors : Fintype.card (Secret params.degrees.length params.m) = 11 ^ 74 := by
  rw [Fintype.card_pi_const, Fintype.card_fin]
  rfl

end Level512
end CSIDH
