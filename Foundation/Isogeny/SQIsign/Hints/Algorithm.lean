module

public import Foundation.Isogeny.SQIsign.Hints.Rotation

/-!
# SQIsign v3.0 Algorithms 4.94–4.95

The signer and verifier work on x-only projective coordinates. A zero
hint repeats the search. A zero precision request means no adjustment.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus

variable {p : Nat} [Modulus p]

/-- Put the chosen projective difference in the second position. -/
def assemble (A : K p) (R S : XZ p) : Triple p := ⟨R, difference A R S, S⟩

theorem assemble_s (A : K p) (R S : XZ p) :
    (assemble A R S).s = difference A (assemble A R S).r (assemble A R S).d := rfl

/-- Algorithm 4.95 lines 10–15. The last two coordinates are exchanged. -/
def raw (A : K p) (e : Nat) (P : XZ p) : Triple p :=
  let M := (A + 2, 4)
  let R := ladder M P (cofactor p e)
  let S := ladder M (partner A P) (cofactor p e)
  assemble A R S

/-- Lines 21–26 of Algorithm 4.94. The fields are named in output order,
so the candidate to be replaced is the second component. -/
def adapt (A : K p) (e t : Nat) (B : Triple p) : Triple p :=
  if t = 0 then B else
    let M := ((A + 2) / 4, 1)
    let other := xADD B.r B.d B.s
    let T := ladder M B.s (lower e t)
    let U := ladder M other (lower e t)
    if switch T U then ⟨B.r, other, B.d⟩ else B

/-- TorsionBasisToHint. A failed search returns none. -/
def toHint (A : K p) (e t : Nat) : Option (Triple p × Wire.Hint) := do
  let h ← search A
  let B := raw A e (candidate A (flag A) h)
  return (adapt A e t B, issue (flag A) h)

/-- TorsionBasisFromHint. As in the specification, this is a candidate
reconstruction. Arbitrary received hints require subsequent validation. -/
def fromHint (A : K p) (e : Nat) (hint : Wire.Hint) : Option (Triple p) :=
  (recover A hint).map (raw A e)

/-- Apply the actual one-byte parser before reconstruction. -/
def fromBytes (A : K p) (e : Nat) (bytes : Wire.Bytes) : Option (Triple p) :=
  (Wire.hint.decode bytes).bind (fromHint A e)

theorem zero_fallback (A : K p) (e : Nat) :
    fromHint A e (false, 0) = (toHint A e 0).map Prod.fst := by
  rw [fromHint, recover, if_pos (by rfl : Wire.hintValue (false, 0) = 0)]
  cases h : search A <;> simp [toHint, h, adapt]

/-- One of the two allowed sign choices at the current precision. -/
def Oriented {A : K p} {n : Nat} (T : Triple p) (B : SIDH.Basis (Points A) n)
    (b : Bool) : Prop :=
  Represents T.r (X B.p) ∧ Represents T.d (X B.q) ∧
    Represents T.s (X (branch B.p B.q b))

theorem Oriented.encodes {A : K p} {n : Nat} {T : Triple p} {B : SIDH.Basis (Points A) n}
    {b : Bool} (h : Oriented T B b) (hn : 0 < n) : Encodes T (rotate B hn b) :=
  permute h.1 h.2.1 h.2.2 hn

namespace Ready

variable {A : K p} {k c h j i : Nat} (H : Ready A k c h)

/-- Computed triple before any precision adjustment. -/
def triple (A : K p) (e h : Nat) := raw A e (candidate A (flag A) h)

include H

theorem signer (e t : Nat) :
    toHint A e t = some (adapt A e t (triple A e h), issue (flag A) h) := by
  simp [toHint, H.hit, triple]

theorem verifier (e : Nat) :
    fromHint A e (issue (flag A) h) = some (triple A e h) := by
  rw [fromHint, recover_issue H.hit]
  rfl

theorem bytes (e : Nat) :
    fromBytes A e (Wire.hint.write (issue (flag A) h)) = some (triple A e h) := by
  rw [fromBytes, Wire.Codec.roundtrip, Option.bind_some, H.verifier]

theorem first_rep (le : j ≤ k) :
    Represents (triple A (j + 1) h).r (X (H.basis le).p) := by
  have rep : Represents (candidate A (flag A) h) (X H.P) :=
    normalize (denominator _ _ _)
  have nz : X H.P ≠ 0 := nonzero_of_nonsquare (nonsquare H.nonzero H.hit)
  have large : 1 < (2 : Nat) ^ (j + 1) := one_lt_pow₀ (by decide) (by omega)
  exact (ladder_correct H.group.regular (unscaled A) rep nz (cofactor p (j + 1))).finite
    (order_nonzero (P := (H.basis le).p) (by rwa [first_order]))

theorem second_rep (le : j ≤ k) :
    Represents (triple A (j + 1) h).d (X (H.basis le).q) := by
  have rep : Represents (partner A (candidate A (flag A) h)) (X H.Q) :=
    partner_rep (normalize (denominator _ _ _))
  have nz : X H.Q ≠ 0 := partner_nonzero (nonsquare H.nonzero H.hit) (point_test H.hit)
  have large : 1 < (2 : Nat) ^ (j + 1) := one_lt_pow₀ (by decide) (by omega)
  exact (ladder_correct H.group.regular (unscaled A) rep nz (cofactor p (j + 1))).finite
    (order_nonzero (P := (H.basis le).q) (by rwa [(H.basis le).second]))

omit H in
theorem triple_s (A : K p) (e h : Nat) :
    (triple A e h).s = difference A (triple A e h).r (triple A e h).d := by
  unfold triple raw
  apply assemble_s

theorem direct (le : j ≤ k) :
    ∃ b, Oriented (triple A (j + 1) h) (H.basis le) b := by
  have large : 1 < (2 : Nat) ^ (j + 1) := one_lt_pow₀ (by decide) (by omega)
  have d := difference_correct H.group.modulus (H.first_rep le) (H.second_rep le)
    (distinct _ large) (branch_roots _ large false)
  rw [← triple_s] at d
  have pick := pick_mem (X (branch (H.basis le).p (H.basis le).q false))
    (X (branch (H.basis le).p (H.basis le).q (!false)))
  rcases pick with eq | eq
  · rw [eq] at d
    exact ⟨false, H.first_rep le, H.second_rep le, d⟩
  · rw [eq] at d
    exact ⟨true, H.first_rep le, H.second_rep le, d⟩

theorem precision (le : j ≤ k) (lt : i ≤ j) (b : Bool) :
    lower (j + 1) (i + 1) • branch (H.basis le).p (H.basis le).q b =
      branch (H.basis (lt.trans le)).p (H.basis (lt.trans le)).q b := by
  rw [branch_lower]
  change branch (_ • cofactor p (j + 1) • H.P) (_ • cofactor p (j + 1) • H.Q) b = _
  rw [← mul_smul, ← mul_smul, cofactor_lower (H.group.dvd (by omega)) (by omega)]
  rfl

theorem ladder_lower (le : j ≤ k) (lt : i < j) {D : XZ p} {b : Bool}
    (d : Represents D (X (branch (H.basis le).p (H.basis le).q b))) :
    Represents (ladder ((A + 2) / 4, 1) D (lower (j + 1) (i + 1)))
      (X (branch (H.basis (lt.le.trans le)).p (H.basis (lt.le.trans le)).q b)) := by
  have gt : 2 < 2 ^ (j + 1) := by
    have h : 1 < (2 : Nat) ^ j := one_lt_pow₀ (by decide) (by omega)
    rw [pow_succ]
    omega
  have rep := ladder_correct H.group.regular (scaled A) d
    (X_nonzero H.group.regular (by rw [branch_order _ (by positivity)]; exact gt))
    (lower (j + 1) (i + 1))
  rw [H.precision le lt.le] at rep
  exact rep.finite (order_nonzero (by
    rw [branch_order _ (by positivity)]
    exact one_lt_pow₀ (by decide) (by omega)))

theorem adjusted (le : j ≤ k) (lt : i < j) :
    ∃ b, Oriented (adapt A (j + 1) (i + 1) (triple A (j + 1) h)) (H.basis le) b ∧
      Oriented (triple A (i + 1) h) (H.basis (lt.le.trans le)) b := by
  obtain ⟨b, view⟩ := H.direct le
  have gt : 2 < 2 ^ (j + 1) := by
    have h : 1 < (2 : Nat) ^ j := one_lt_pow₀ (by decide) (by omega)
    rw [pow_succ]
    omega
  have large : 1 < (2 : Nat) ^ (i + 1) := one_lt_pow₀ (by decide) (by omega)
  have other := xADD_correct view.1 view.2.1 (distinct _ (by omega))
    (branch_roots _ (by omega) b) view.2.2
    (X_nonzero H.group.regular (by rw [branch_order _ (by positivity)]; exact gt))
  have r := H.first_rep (lt.le.trans le)
  have s := H.second_rep (lt.le.trans le)
  have t := H.ladder_lower le lt view.2.2
  have u := H.ladder_lower le lt other
  have choice := adjust H.group.modulus r s (distinct _ large) (branch_roots _ large b) t u
  rw [← triple_s] at choice
  simp only [adapt, Nat.succ_ne_zero, if_false]
  split at choice
  · rename_i e
    rw [if_pos e]
    exact ⟨!b, ⟨view.1, view.2.1, other⟩, r, s, choice⟩
  · rename_i e
    rw [if_neg e]
    exact ⟨b, view, r, s, choice⟩

end Ready
end SQIsign.Hints
