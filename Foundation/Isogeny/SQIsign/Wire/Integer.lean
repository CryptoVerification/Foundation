module

public import Foundation.Isogeny.SQIsign.Wire.Codec

/-!
# Little-endian unsigned integers with canonical bounds

Reading checks the entire word against the bound before converting to
`Fin` or `BitVec`. In particular unused high bits must be zero.
-/

@[expose] public section

namespace SQIsign.Wire

/-- Least significant octet first, exactly n octets. -/
def little : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, x => UInt8.ofNat x :: little n (x / 256)

/-- Parse precisely the requested number of octets without truncation. -/
def readLE : Nat → Bytes → Option (Nat × Bytes)
  | 0, b => some (0, b)
  | _ + 1, [] => none
  | n + 1, a :: b => (readLE n b).map fun z => (a.toNat + 256 * z.1, z.2)

theorem little_length (n x : Nat) : (little n x).length = n := by
  induction n generalizing x <;> simp_all [little]

theorem read_little (n x : Nat) (r : Bytes) (fits : x < 256 ^ n) :
    readLE n (little n x ++ r) = some (x, r) := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using fits
    subst x
    rfl
  | succ n ih =>
    rw [pow_succ] at fits
    have h : x / 256 < 256 ^ n := (Nat.div_lt_iff_lt_mul (by decide)).mpr fits
    rw [little, List.cons_append, readLE, ih _ h]
    change some (x % 256 + 256 * (x / 256), r) = _
    rw [Nat.mod_add_div]

theorem little_read (n : Nat) (b : Bytes) (x : Nat) (r : Bytes)
    (ok : readLE n b = some (x, r)) : little n x ++ r = b := by
  induction n generalizing b x with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | succ n ih =>
    cases b with
    | nil => contradiction
    | cons a b =>
      rw [readLE] at ok
      obtain ⟨⟨y, w⟩, h, he⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have ha : a.toNat < 256 := a.toNat_lt
      have head : UInt8.ofNat (a.toNat + 256 * y) = a := by
        change UInt8.ofFin ⟨(a.toNat + 256 * y) % 256, _⟩ = a
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rw [little, head, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, zero_add,
        List.cons_append, ih _ _ h]

/-- Range-limited field, checking the bound before converting. -/
def bounded (n k : Nat) (fits : k ≤ 256 ^ n) : Codec (Fin k) where
  size := n
  write := fun x => little n x.val
  read := fun b => do
    let (v, r) ← readLE n b
    if h : v < k then some (⟨v, h⟩, r) else none
  length := fun x => little_length n x.val
  read_write := by
    intro x r
    simp [read_little n x.val r (x.isLt.trans_le fits), x.isLt]
  write_read := by
    intro b x r h
    cases e : readLE n b with
    | none => simp [e] at h
    | some z =>
      rcases z with ⟨v, w⟩
      simp only [e, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact little_read _ _ _ _ e
      · contradiction

/-- A high bit outside the field or a value equal to the modulus is
rejected, even when further fields follow. -/
theorem reject_range (n k : Nat) (fits : k ≤ 256 ^ n) (v : Nat) (r : Bytes)
    (lo : k ≤ v) (hi : v < 256 ^ n) :
    (bounded n k fits).read (little n v ++ r) = none := by
  simp [bounded, read_little n v r hi, not_lt.mpr lo]

/-- Round the bit width up to a whole number of bytes. -/
def octets (w : Nat) := (w + 7) / 8

theorem capacity (w : Nat) : 2 ^ w ≤ 256 ^ octets w := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold octets; omega)

/-- Little-endian fixed-width binary word with checked high padding. -/
def word (w : Nat) : Codec (BitVec w) :=
  (bounded (octets w) (2 ^ w) (capacity w)).via
    ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

/-- Minimum octet count for the representatives 0 through p−1, for p ≥ 2. -/
def fieldBytes (p : Nat) := octets ((p - 1).log2 + 1)

theorem field_capacity (p : Nat) : p ≤ 256 ^ fieldBytes p := by
  apply le_trans _ (capacity _)
  have := Nat.lt_log2_self (n := p - 1)
  omega

/-- Canonical representatives of prime field elements. -/
def field (p : Nat) := bounded (fieldBytes p) p (field_capacity p)

end SQIsign.Wire
