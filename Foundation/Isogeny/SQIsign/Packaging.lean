module

public import Foundation.Isogeny.SQIsign.Parity

/-!
# Recovering the product kernel from the transmitted matrix

The auxiliary basis change is inverted on the source points. The second
matrix describes the corresponding change on the challenge. After compression,
only the two reconstructed bases and that second matrix are available.
-/

@[expose] public section

namespace SQIsign.Kani

variable {C A B T : Type} [AddCommGroup C] [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] {q d e : Nat}

/-- A predicate on a pair of bases stating exactly what kernel they generate. -/
def Presents (f : C × B →+ A × T) (X : C × C) (Y : B × B) :=
  ∀ z, f z = 0 ↔ ∃ i j : ℤ,
    z = i • ((4 : Nat) • (X.1, Y.1)) + j • ((4 : Nat) • (X.2, Y.2))

/-- Both coordinates may be negated at the same time. -/
theorem Presents.flip {f : C × B →+ A × T} {X : C × C} {Y : B × B}
    (h : Presents f X Y) : Presents f (-X) (-Y) := by
  intro z
  rw [← neg_eq_zero, ← map_neg, h]
  simp only [Prod.fst_neg, Prod.snd_neg, ← Prod.neg_mk, smul_neg, ← neg_add, neg_eq_iff_eq_neg]

/-- The invariant of the two changes of basis in Algorithm 3.9. -/
structure Packing (K : Diamond C A B T q d) (e : Nat) (X : C × C) (Y : B × B)
    (m : Matrix (e + 2)) where
  /-- Starting commitment basis. -/
  points : A × A
  /-- The order and generation properties on the geometric torsion. -/
  full : Full e points
  /-- Precision of the challenge basis reconstructed from its hint. -/
  bounded : Bounded (e + 2) X
  /-- Coordinate transformation from the auxiliary basis. -/
  change : Matrix (e + 2)
  /-- Auxiliary basis precision. -/
  auxBound : Bounded (e + 2) Y
  /-- Independence of the original commitment basis. -/
  independent : ∀ a b : Nat, a • points.1 + b • points.2 = 0 →
    2 ^ (e + 2) ∣ a ∧ 2 ^ (e + 2) ∣ b
  /-- First change of basis, with one sign for the entire pair. -/
  auxiliary : act Y change = along K.ψ.map points ∨ act Y change = -along K.ψ.map points
  /-- Second change of basis, with an independent choice of sign. -/
  challenge : let Z := act (along K.φ.dual points) (inverse change)
              act X m = Z ∨ act X m = -Z

namespace Packing

variable {K : Diamond C A B T q d} {X : C × C} {Y : B × B} {m : Matrix (e + 2)}
    (P : Packing K e X Y m)

include P

/-- The sampler need not supply a determinant test or inverse matrix. -/
theorem unit (sum : q + d = 2 ^ e) (odd : Odd q) (positive : 0 < e) :
    Odd (det P.change).val := by
  have e2 : 2 ∣ 2 ^ e := dvd_pow_self _ positive.ne'
  have hd : Odd d := by
    obtain ⟨a, ha⟩ := odd
    obtain ⟨b, hb⟩ := e2
    exact ⟨b - a - 1, by omega⟩
  let B : SIDH.Basis A (2 ^ (e + 2)) :=
    ⟨P.points.1, P.points.2, congrArg Prod.fst P.full.bounded,
      congrArg Prod.snd P.full.bounded, P.independent⟩
  have h := separated (Base.transport B K.ψ.map K.ψ.dual hd K.ψ.left)
  have k : (2 ^ (e + 1) : Nat) • (along K.ψ.map P.points).1 ≠ 0 ∧
      (2 ^ (e + 1) : Nat) • (along K.ψ.map P.points).2 ≠ 0 ∧
      (2 ^ (e + 1) : Nat) • (along K.ψ.map P.points).1 ≠
        (2 ^ (e + 1) : Nat) • (along K.ψ.map P.points).2 := h
  apply unit_of_top Y P.auxBound P.change
  all_goals rcases P.auxiliary with a | a <;> simp only [a, Prod.fst_neg, Prod.snd_neg,
    smul_neg, neg_ne_zero, ne_eq, neg_inj] <;> tauto

theorem restored (unit : Odd (det P.change).val) :
    let W := act (along K.ψ.map P.points) (inverse P.change)
    W = Y ∨ W = -Y := by
  have eq := (undo Y P.auxBound P.change unit).1
  rcases P.auxiliary with a | a
  · rw [a] at eq
    exact .inl eq
  · rw [a, act_neg] at eq
    exact .inr (neg_eq_iff_eq_neg.mp eq)

theorem presents (positive : 0 < e) (sum : q + d = 2 ^ e) (odd : Odd q) :
    Presents K.verify (act X m) Y ∨ Presents K.verify (-act X m) Y := by
  have unit := P.unit sum odd positive
  have inv := (undo P.points P.full.bounded P.change unit).2
  have basis := (P.full.change (inverse P.change) P.change inv).spans
  have h : Presents K.verify (act (along K.φ.dual P.points) (inverse P.change))
      (act (along K.ψ.map P.points) (inverse P.change)) := by
    rw [← natural, ← natural]
    exact K.generators sum odd basis
  rcases P.restored unit with a | a
  · rw [a] at h
    rcases P.challenge with b | b
    · rw [b]; exact .inl h
    · rw [b, neg_neg]; exact .inr h
  · rw [a] at h
    have t := h.flip
    rw [neg_neg] at t
    rcases P.challenge with b | b
    · rw [b]; exact .inr t
    · rw [b]; exact .inl t

/-- The verifier may read the same signed basis or its simultaneous negative. -/
theorem normalized (positive : 0 < e) (sum : q + d = 2 ^ e) (odd : Odd q) :
    Presents K.verify (act X (normalize m)) Y ∨ Presents K.verify (-act X (normalize m)) Y := by
  rcases normalize_act X m P.bounded with h | h
  · rw [h]
    exact P.presents positive sum odd
  · rw [h, neg_neg]
    exact (P.presents positive sum odd).symm

end Packing
end SQIsign.Kani
