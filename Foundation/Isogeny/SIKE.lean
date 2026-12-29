module

public import Foundation.Isogeny.SIKE.Protocol
public import Foundation.Isogeny.CSIDH.Primality

/-!
# Public parameters of the four historical uncompressed SIKE sets

Sizes, secret-width truncation and primality of all four characteristics
are checked in the kernel. These numerical checks do not imply security.
-/

@[expose] public section

namespace SIKE

/-- Table 1.6.1. -/
def p434 : Sizes := ⟨216, 137, 128, 128⟩
/-- Table 1.6.3. -/
def p503 : Sizes := ⟨250, 159, 192, 192⟩
/-- Table 1.6.5. -/
def p610 : Sizes := ⟨305, 192, 192, 192⟩
/-- Table 1.6.7. -/
def p751 : Sizes := ⟨372, 239, 256, 256⟩

namespace Sizes

/-- Public characteristic from the two torsion factors. -/
def modulus (s : Sizes) := 2 ^ s.two * 3 ^ s.three - 1

/-- Uncompressed key, public key, ciphertext and session-key byte lengths. -/
def lengths (s : Sizes) :=
  let pk := 6 * ((s.modulus.log2 + 8) / 8)
  let sk := pk + s.n / 8 + ((3 ^ s.three : Nat).log2 + 7) / 8
  (sk, pk, pk + s.n / 8, s.k / 8)

theorem factors (s : Sizes) (l : Nat) (h : l.Prime) (dvd : l ∣ s.modulus + 1) :
    l ∈ [2, 3] := by
  rw [modulus, Nat.sub_add_cancel (show 0 < 2 ^ s.two * 3 ^ s.three by positivity)] at dvd
  rcases h.dvd_mul.mp dvd with d | d
  · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp
      (h.dvd_of_dvd_pow d)))
  · have := (Nat.prime_dvd_prime_iff_eq h Nat.prime_three).mp (h.dvd_of_dvd_pow d)
    simp [this]

end Sizes

private def witness (s : Sizes) (a b : Nat) : Nat × Nat :=
  let u := (b * s.modulus + 1) / (a*a + 1)
  ((a*a - 1)*u % s.modulus, 2*a*u % s.modulus)

set_option maxRecDepth 15000 in
/-- Public p434 certificate. -/
theorem prime434 : p434.modulus.Prime := by
  apply CSIDH.Certificate.prime 1 434 (witness p434 2 2) [2, 3] _ _ _ p434.factors
  all_goals decide +kernel

set_option maxRecDepth 15000 in
/-- Public p503 certificate. -/
theorem prime503 : p503.modulus.Prime := by
  apply CSIDH.Certificate.prime 1 503 (witness p503 2 2) [2, 3] _ _ _ p503.factors
  all_goals decide +kernel

set_option maxRecDepth 15000 in
/-- Public p610 certificate. -/
theorem prime610 : p610.modulus.Prime := by
  apply CSIDH.Certificate.prime 1 610 (witness p610 6 31) [2, 3] _ _ _ p610.factors
  all_goals decide +kernel

set_option maxRecDepth 15000 in
/-- Public p751 certificate. -/
theorem prime751 : p751.modulus.Prime := by
  apply CSIDH.Certificate.prime 1 751 (witness p751 5 21) [2, 3] _ _ _ p751.factors
  all_goals decide +kernel

set_option maxRecDepth 10000 in
/-- All byte lengths in the uncompressed table. -/
theorem lengths : [p434, p503, p610, p751].map Sizes.lengths =
    [(374, 330, 346, 16), (434, 378, 402, 24), (524, 462, 486, 24), (644, 564, 596, 32)] := by
  decide +kernel

end SIKE
