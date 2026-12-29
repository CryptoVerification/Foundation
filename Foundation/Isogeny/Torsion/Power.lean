module

public import Foundation.Isogeny.Torsion.Coordinates
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# From a one-layer torsion bound to completeness at every power

The map x ↦ n • x from the mn-torsion to the m-torsion has fibers that
embed into the n-torsion by subtraction of a representative. This requires
neither a finite ambient group nor surjectivity of multiplication.
-/

@[expose] public section

namespace Isogeny.Torsion

variable {G : Type} [AddCommGroup G] {m n : ℕ}

/-- The kernel of multiplication by n in an arbitrary additive group. -/
abbrev Killed (G : Type) [AddCommGroup G] (n : ℕ) := {x : G // n • x = 0}

/-- Finiteness is part of the bound, as Nat.card vanishes on infinite types. -/
def RankTwo (G : Type) [AddCommGroup G] (n : ℕ) :=
  Finite (Killed G n) ∧ Nat.card (Killed G n) ≤ n ^ 2

/-- The last layer of an mn-torsion point. -/
def layer (m n : ℕ) (x : Killed G (m * n)) : Killed G m :=
  ⟨n • x.val, by rw [← mul_smul]; exact x.property⟩

/-- Separate the last layer and the displacement from a fixed lift. -/
noncomputable def splitLayer (m n : ℕ) :
    Killed G (m * n) ↪ Killed G m × Killed G n := by
  let _ : Nonempty (Killed G (m * n)) := ⟨⟨0, smul_zero _⟩⟩
  let rep := Function.invFun (layer (G := G) m n)
  have h (x : Killed G (m * n)) : n • (x.val - (rep (layer m n x)).val) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact congrArg Subtype.val (Function.invFun_eq (f := layer m n) ⟨x, rfl⟩).symm
  refine ⟨fun x => (layer m n x, ⟨_, h x⟩), ?_⟩
  intro x y he
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  have e : x.val - (rep (layer m n x)).val = y.val - (rep (layer m n y)).val :=
    congrArg Subtype.val hb
  rw [ha] at e
  exact Subtype.ext (sub_left_inj.mp e)

theorem RankTwo.mul (hm : RankTwo G m) (hn : RankTwo G n) : RankTwo G (m * n) := by
  let _ := hm.1
  let _ := hn.1
  let e := splitLayer (G := G) m n
  refine ⟨Finite.of_injective _ e.injective, (Nat.card_le_card_of_injective _ e.injective).trans ?_⟩
  rw [Nat.card_prod, mul_pow]
  exact Nat.mul_le_mul hm.2 hn.2

theorem RankTwo.pow (h : RankTwo G m) (f : ℕ) : RankTwo G (m ^ f) := by
  induction f with
  | zero =>
    rw [pow_zero]
    have hz (x : Killed G 1) : x.val = 0 := by simpa using x.property
    let _ : Subsingleton (Killed G 1) :=
      ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩
    let _ : Nonempty (Killed G 1) := ⟨⟨0, smul_zero _⟩⟩
    exact ⟨inferInstance, by rw [Nat.card_unique, one_pow]⟩
  | succ f ih =>
    rw [pow_succ]
    exact ih.mul h

/-- Every linear combination of the two generators is killed by n. -/
def combination [NeZero n] (B : SIDH.Basis G n) (z : ZMod n × ZMod n) : Killed G n :=
  ⟨coordinates B z, by
    change n • (z.1.val • B.p + z.2.val • B.q) = 0
    rw [smul_add, smul_comm n, B.left, smul_comm n, B.right, smul_zero, smul_zero, zero_add]⟩

theorem RankTwo.bijective [NeZero n] (h : RankTwo G n) (B : SIDH.Basis G n) :
    Function.Bijective (combination B) := by
  let _ := h.1
  have hi : Function.Injective (combination B) := fun _ _ he =>
    coordinates_injective B (congrArg Subtype.val he)
  refine (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi, le_antisymm (Nat.card_le_card_of_injective _ hi) ?_⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod n), ZMod.card, ← sq]
  exact h.2

theorem RankTwo.full [NeZero n] (h : RankTwo G n) (B : SIDH.Basis G n) (x : G)
    (hx : n • x = 0) : ∃! z, coordinates B z = x := by
  obtain ⟨z, hz⟩ := (h.bijective B).surjective ⟨x, hx⟩
  have e : coordinates B z = x := congrArg Subtype.val hz
  exact ⟨z, e, fun _ hy => coordinates_injective B (hy.trans e.symm)⟩

end Isogeny.Torsion
