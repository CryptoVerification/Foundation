module

public import Foundation.Isogeny.SQIsign.Parity

/-!
# Changing bases of rational two-power torsion

At fixed signs, the basis matrix exists and is unique. In particular
no extra determinant or matrix existence assumption is needed.
-/

@[expose] public section

namespace SQIsign.Kani

open Isogeny Isogeny.Modulus Hints

variable {e : Nat} {G : Type} [AddCommGroup G]

theorem bounded (B : SIDH.Basis G (2 ^ e)) : Bounded e (B.p, B.q) :=
  Prod.ext B.left B.right

private theorem column (B : SIDH.Basis G (2 ^ e)) (a b : BitVec e) :
    Torsion.coordinates B (a.toNat, b.toNat) = a.toNat • B.p + b.toNat • B.q := by
  change ((a.toNat : ZMod (2 ^ e)).val • B.p + (b.toNat : ZMod (2 ^ e)).val • B.q) = _
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

theorem act_injective (B : SIDH.Basis G (2 ^ e)) :
    Function.Injective (act (e := e) (B.p, B.q)) := by
  intro m n h
  simp only [act, Prod.mk.injEq, ← column] at h
  have a := Torsion.coordinates_injective B h.1
  have b := Torsion.coordinates_injective B h.2
  apply value_injective
  intro i
  fin_cases i
  · exact congrArg Prod.fst a
  · exact congrArg Prod.fst b
  · exact congrArg Prod.snd a
  · exact congrArg Prod.snd b

/-- Coordinates in the first basis yield the two columns of the unique matrix. -/
theorem express (rank : Torsion.RankTwo G 2) (B : SIDH.Basis G (2 ^ e))
    (x y : G) (hx : (2 ^ e : Nat) • x = 0) (hy : (2 ^ e : Nat) • y = 0) :
    ∃! m : Matrix e, act (B.p, B.q) m = (x, y) := by
  obtain ⟨⟨a, c⟩, ac, _⟩ := (rank.pow e).full B x hx
  obtain ⟨⟨b, d⟩, bd, _⟩ := (rank.pow e).full B y hy
  have h : act (B.p, B.q) (Kani.words (e := e) a b c d) = (x, y) := by
    obtain ⟨u, v, w, z⟩ := components (e := e) a b c d
    unfold value at u v w z
    simp only [act, ← column, u, v, w, z, ac, bd]
  exact ⟨_, h, fun _ h' => act_injective B (h'.trans h.symm)⟩

theorem change {p : Nat} [Modulus p] {A : K p} (B C : SIDH.Basis (Points A) (2 ^ e)) :
    ∃! m : Matrix e, act (B.p, B.q) m = (C.p, C.q) :=
  express (Torsion.doubling A (Modulus.odd p)) B C.p C.q C.left C.right

/-- The lower layer is covered by the restriction of the same independent pair. -/
theorem full (rank : Torsion.RankTwo G 2) (B : SIDH.Basis G (2 ^ (e + 2))) :
    Full e (B.p, B.q) where
  bounded := bounded B
  span x hx := by
    obtain ⟨⟨a, b⟩, rfl, _⟩ := (rank.pow _).full B x hx
    exact ⟨a.val, b.val, by rw [natCast_zsmul, natCast_zsmul]; rfl⟩
  divide x hx := by
    let C := Base.restrict B (show e ≤ e + 2 by omega)
    obtain ⟨⟨a, b⟩, eq, _⟩ := (rank.pow _).full C x hx
    refine ⟨a.val • B.p + b.val • B.q, ?_⟩
    change a.val • ((2 ^ (e + 2 - e) : Nat) • B.p) +
      b.val • ((2 ^ (e + 2 - e) : Nat) • B.q) = x at eq
    rw [show e + 2 - e = 2 by omega, show (2 : Nat) ^ 2 = 4 by decide] at eq
    rw [smul_add, smul_comm (4 : Nat) a.val, smul_comm (4 : Nat) b.val, eq]

theorem invertible (B C : SIDH.Basis G (2 ^ (e + 1))) {m : Matrix (e + 1)}
    (h : act (B.p, B.q) m = (C.p, C.q)) :
    Odd (det m).val ∧ act (C.p, C.q) (inverse m) = (B.p, B.q) := by
  obtain ⟨l, r, ne⟩ := separated C
  have odd := unit_of_top _ (bounded B) m (by rw [h]; exact l) (by rw [h]; exact r)
    (by rw [h]; exact ne)
  exact ⟨odd, h ▸ (undo _ (bounded B) m odd).1⟩

end SQIsign.Kani
