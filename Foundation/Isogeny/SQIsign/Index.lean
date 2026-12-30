module

public import Foundation.Isogeny.SQIsign.Inert

/-!
# Index of the sampled left ideal

The two residual coordinates give a complete system of additive cosets.
This determines the square of the ideal norm even for composite N.
-/

@[expose] public section

namespace SQIsign.Quat

open Isogeny
noncomputable section

variable (p : Nat) [Modulus p]

def coordinates : Coeff ≃+ order p :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (entry p) (fun a b => (entry_add p a b).symm))
    ⟨entry_injective p, entry_onto p⟩

def residuePair (n : Nat) (x y : ℤ) : Coeff →+ ZMod n × ZMod n :=
  AddMonoidHom.mk' (fun v =>
    (↑(v.1 - x*v.2.2.1 + (y+1)*v.2.2.2), ↑(v.2.1 - y*v.2.2.1 - x*v.2.2.2))) (by
      rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
      simp only [Prod.mk_add_mk, Prod.mk.injEq]
      push_cast
      constructor <;> ring)

variable {n : Nat} {x y : ℤ}

theorem kernel_eq (pos : 0 < n) (h : valid p n x y) :
    (inert p n x y).toAddSubgroup =
      ((residuePair n x y).comp (coordinates p).symm.toAddMonoidHom).ker := by
  ext z
  obtain ⟨⟨a,b,c,d⟩, rfl⟩ := entry_onto p z
  have eq : (coordinates p).symm (entry p (a,b,c,d)) = (a,b,c,d) :=
    (coordinates p).symm_apply_apply _
  change entry p (a,b,c,d) ∈ inert p n x y ↔ residuePair n x y ((coordinates p).symm _) = 0
  rw [eq, basis p pos h]
  change _ ↔ ((↑(a-x*c+(y+1)*d), ↑(b-y*c-x*d)) : ZMod n × ZMod n) = (0,0)
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨r,s,t,u⟩, he, _⟩
    have e := entry_injective p he
    simp only [lattice, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    exact ⟨⟨r,by ring⟩,⟨s,by ring⟩⟩
  · rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
    apply existsUnique_of_exists_of_unique _ (fun _ _ hu hv =>
      lattice_injective pos x y (entry_injective p (hu.trans hv.symm)))
    refine ⟨(r,s,c,d), congrArg (entry p) ?_⟩
    simp only [lattice, ← hr, ← hs, Prod.mk.injEq]
    exact ⟨by ring,by ring,trivial⟩

/-- This is an additive quotient. The left ideal need not be two-sided. -/
def cosets (pos : 0 < n) (h : valid p n x y) :
    order p ⧸ (inert p n x y).toAddSubgroup ≃+ ZMod n × ZMod n :=
  (QuotientAddGroup.quotientAddEquivOfEq (kernel_eq p pos h)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (by
      have : NeZero n := ⟨pos.ne'⟩
      rintro ⟨u,v⟩
      refine ⟨coordinates p (u.val,v.val,0,0), ?_⟩
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
      simp [residuePair]))

theorem index (pos : 0 < n) (h : valid p n x y) :
    Nat.card (order p ⧸ (inert p n x y).toAddSubgroup) = n ^ 2 := by
  have : NeZero n := ⟨pos.ne'⟩
  rw [Nat.card_congr (cosets p pos h).toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card, sq]

end
end SQIsign.Quat
