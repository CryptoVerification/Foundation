module

public import Foundation.Isogeny.CRS.Walk
public import Foundation.Isogeny.CSIDH.Parameters

/-!
# Public data from De Feo, Kieffer and Smith, §§4 and 6

The trace is the one reported for the given starting curve. Its consistency with
point counting on that specific curve is separate from the arithmetic checks.
-/

@[expose] public section

namespace CRS.DKS

/-- The prime factors in the published definition of the modulus. -/
def factors : List ℕ := 2 :: 379 :: CSIDH.Level512.degrees.erase 587

/-- The 512-bit prime field. -/
def p : ℕ := 7 * factors.prod - 1

theorem size : 2 ^ 511 < p ∧ p < 2 ^ 512 ∧ p % 8 = 1 := by decide +kernel

private theorem complete (l : ℕ) (pr : l.Prime) (div : l ∣ p + 1) : l ∈ 7 :: factors := by
  have h : p + 1 = 7 * factors.prod := by decide +kernel
  rw [h] at div
  rcases pr.dvd_mul.mp div with h | h
  · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp h))
  · obtain ⟨a, ha, hla⟩ := (Prime.dvd_prod_iff pr.prime).mp h
    have check : factors.all (fun k => decide k.Prime) = true := by decide +kernel
    have hp := of_decide_eq_true (List.all_eq_true.mp check a ha)
    rw [(Nat.prime_dvd_prime_iff_eq pr hp).mp hla]
    exact List.mem_cons_of_mem _ ha

/-- Coordinates of (16+i)/(16−i) with i² = −3. -/
def witness : ℕ × ℕ :=
  let t := (p + 1) / 259
  ((253 * t) % p, (32 * t) % p)

set_option maxRecDepth 10000 in
/-- Certificate checked by the Lean kernel. -/
theorem prime : p.Prime := by
  apply CSIDH.Certificate.prime 3 512 witness (7 :: factors) _ _ _ complete
  all_goals decide +kernel

/-- Reported trace of Frobenius on the starting curve. -/
def trace : ℤ :=
  -147189550172528104900422131912266898599387555512924231762107728432541952979290

/-- The reported Montgomery coefficient, split into decimal limbs. -/
def start : ℕ :=
  108613385046492803838599501407729470077036464083728319343246605668887327977789 * 10 ^ 77 +
    32142488253565145603672591944602210571423767689240032829444439469242521864171

/-- Parameters for π = trace/2 + 2√−D. -/
def params : Parameters where
  p := p
  u := trace / 2
  D := (p - (trace / 2).natAbs ^ 2) / 4
  f := 2
  prime := prime
  large := by decide +kernel
  positive := by decide +kernel
  index := by decide
  norm := by decide +kernel
  ordinary := by decide +kernel

theorem trace_eq : 2 * params.u = trace := by decide +kernel

theorem regular : start < p ∧ start ^ 2 % p ≠ 4 := by decide +kernel

/-- Tables 3–4 in Algorithm 8 order. For two-way steps the orientation is
arbitrary. For one-way steps the first eigenvalue has the listed small degree. -/
def rows : List Row :=
  [⟨.ee, 23, 7, 13, 20, 0⟩,
   ⟨.ee, 41, 5, 8, 11, 0⟩,
   ⟨.ee, 43, 9, 19, 10, 0⟩,
   ⟨.ee, 47, 11, 17, 9, 0⟩,
   ⟨.ee, 73, 17, 30, 6, 0⟩,
   ⟨.ee, 89, 47, 53, 5, 0⟩,
   ⟨.ee, 107, 5, 64, 4, 0⟩,
   ⟨.ee, 109, 28, 35, 4, 0⟩,
   ⟨.ee, 113, 6, 94, 4, 0⟩,
   ⟨.ee, 131, 16, 90, 3, 0⟩,
   ⟨.ee, 151, 37, 102, 3, 0⟩,
   ⟨.ee, 157, 15, 136, 2, 0⟩,
   ⟨.ee, 163, 42, 97, 2, 0⟩,
   ⟨.ee, 167, 72, 109, 2, 0⟩,
   ⟨.ee, 191, 111, 117, 2, 0⟩,
   ⟨.ee, 193, 113, 152, 2, 0⟩,
   ⟨.ee, 197, 169, 190, 2, 0⟩,
   ⟨.ee, 223, 30, 52, 2, 0⟩,
   ⟨.ee, 229, 167, 181, 2, 0⟩,
   ⟨.ee, 241, 55, 92, 1, 0⟩,
   ⟨.ee, 251, 19, 66, 1, 0⟩,
   ⟨.ee, 257, 95, 211, 1, 0⟩,
   ⟨.ee, 277, 47, 165, 1, 0⟩,
   ⟨.ee, 283, 217, 253, 1, 0⟩,
   ⟨.ee, 293, 99, 219, 1, 0⟩,
   ⟨.ee, 307, 64, 283, 1, 0⟩,
   ⟨.ee, 317, 136, 310, 1, 0⟩,
   ⟨.ee, 349, 53, 79, 1, 0⟩,
   ⟨.ee, 359, 20, 341, 1, 0⟩,
   ⟨.vv, 3, 1, 2, 409, 1⟩,
   ⟨.vv, 5, 1, 4, 409, 1⟩,
   ⟨.vv, 7, 1, 6, 409, 1⟩,
   ⟨.vv, 11, 1, 10, 409, 1⟩,
   ⟨.vv, 13, 1, 12, 409, 1⟩,
   ⟨.vv, 17, 1, 16, 409, 1⟩,
   ⟨.vv, 103, 1, 102, 409, 1⟩,
   ⟨.vv, 19, 11, 12, 81, 3⟩,
   ⟨.vv, 31, 8, 27, 34, 5⟩,
   ⟨.vv, 61, 3, 20, 34, 5⟩,
   ⟨.vv, 29, 22, 25, 10, 7⟩,
   ⟨.vv, 71, 32, 51, 10, 7⟩,
   ⟨.vv, 37, 7, 21, 6, 9⟩,
   ⟨.ve, 523, 1, 401, 409, 1⟩,
   ⟨.ve, 821, 1, 692, 409, 1⟩,
   ⟨.ve, 947, 946, 604, 409, 1⟩,
   ⟨.ve, 1723, 1722, 622, 409, 1⟩,
   ⟨.ve, 661, 364, 77, 81, 3⟩,
   ⟨.ve, 1013, 45, 817, 54, 4⟩,
   ⟨.ve, 1181, 243, 560, 54, 4⟩,
   ⟨.ve, 1321, 735, 638, 34, 5⟩,
   ⟨.ve, 547, 9, 25, 10, 7⟩,
   ⟨.ve, 881, 704, 606, 7, 8⟩,
   ⟨.ve, 1693, 1252, 159, 6, 9⟩]

theorem count : rows.length = 53 := by decide +kernel

theorem distinct : (rows.map Row.l).Nodup := by decide +kernel

set_option maxRecDepth 10000 in
/-- Both eigenvalues, the split condition, and the extension constraints are checked. -/
theorem checked (r : Row) (h : r ∈ rows) : r.Valid params := by
  have c : rows.all (fun row => decide (row.Valid params)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp c r h)

end CRS.DKS
