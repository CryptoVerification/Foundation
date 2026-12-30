module

public import Foundation.Isogeny.SQIsign.Order
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The kernel and factorization rules of the Deuring correspondence

Equation (3) of the specification is the common kernel for a left
ideal. The Galois connection identifies exactly the closed ideals and
closed subgroups. Factorization here is in additive groups. Realizing
the action by geometric endomorphisms and descent as algebraic maps
are separate requirements.
-/

@[expose] public section

namespace SQIsign.Deuring

open Isogeny

variable {R G : Type} [Ring R] [AddCommGroup G] (ρ : R →+* AddMonoid.End G)

/-- The subgroup cut out by all the equations in I. -/
def kernel (I : Ideal R) : AddSubgroup G where
  carrier := {P | ∀ a ∈ I, ρ a P = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' h k a ha := by rw [map_add, h a ha, k a ha, zero_add]
  neg_mem' h a ha := by rw [map_neg, h a ha, neg_zero]

/-- Endomorphisms killing a subgroup form a left ideal. -/
def annihilator (H : AddSubgroup G) : Ideal R where
  carrier := {a | ∀ P ∈ H, ρ a P = 0}
  zero_mem' P _ := by rw [map_zero]; rfl
  add_mem' {a b} h k P hp := by
    rw [map_add]
    change ρ a P + ρ b P = 0
    rw [h P hp, k P hp, zero_add]
  smul_mem' a b h P hp := by
    rw [smul_eq_mul, map_mul]
    change ρ a (ρ b P) = 0
    rw [h P hp, map_zero]

theorem adjunction (I : Ideal R) (H : AddSubgroup G) :
    H ≤ kernel ρ I ↔ I ≤ annihilator ρ H :=
  ⟨fun h a ha _ hp => h hp a ha, fun h P hp _ ha => h ha P hp⟩

theorem kernel_closed (I : Ideal R) :
    kernel ρ (annihilator ρ (kernel ρ I)) = kernel ρ I := by
  have h := (adjunction ρ I (kernel ρ I)).mp le_rfl
  exact le_antisymm (fun _ hp a ha => hp a (h ha)) ((adjunction ρ _ _).mpr le_rfl)

theorem ideal_closed (H : AddSubgroup G) :
    annihilator ρ (kernel ρ (annihilator ρ H)) = annihilator ρ H := by
  have h := (adjunction ρ (annihilator ρ H) H).mpr le_rfl
  exact le_antisymm (fun _ ha P hp => ha P (h hp)) ((adjunction ρ _ _).mp le_rfl)

/-- The part of the contravariant correspondence obtainable from the action alone. -/
def closed :
    {I : Ideal R // annihilator ρ (kernel ρ I) = I} ≃
      {H : AddSubgroup G // kernel ρ (annihilator ρ H) = H} where
  toFun I := ⟨kernel ρ I.val, kernel_closed ρ _⟩
  invFun H := ⟨annihilator ρ H.val, ideal_closed ρ _⟩
  left_inv I := Subtype.ext I.property
  right_inv H := Subtype.ext H.property

/-- Equation (4) for additive maps through the canonical quotient. -/
theorem descends (H : AddSubgroup G) (a : R) :
    a ∈ annihilator ρ H ↔
      ∃! ψ : G ⧸ H →+ G, ψ.comp (QuotientAddGroup.mk' H) = ρ a := by
  constructor
  · intro h
    refine ⟨QuotientAddGroup.lift H (ρ a) (fun _ hp => h _ hp), rfl, ?_⟩
    intro ψ eq
    apply DFunLike.ext
    intro x
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    exact DFunLike.congr_fun eq P
  · rintro ⟨ψ, eq, _⟩ P hp
    have e : QuotientAddGroup.mk' H P = 0 := by
      rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
      exact hp
    rw [← eq]
    change ψ (QuotientAddGroup.mk' H P) = 0
    rw [e, map_zero]

theorem generated (S : Set R) (P : G) :
    P ∈ kernel ρ (Ideal.span S) ↔ ∀ a ∈ S, ρ a P = 0 := by
  refine ⟨fun h a ha => h a (Ideal.subset_span ha), fun h => ?_⟩
  have t : Ideal.span S ≤ annihilator ρ (AddSubgroup.zmultiples P) := by
    apply Ideal.span_le.mpr
    intro a ha Q hq
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    rw [map_zsmul, h a ha, smul_zero]
  exact (adjunction ρ _ _).mpr t (AddSubgroup.mem_zmultiples P)

variable {p : Nat} [Modulus p]

/-- The generated left ideal in Algorithm 4.76. -/
def pair (γ : Quat.order p) (n : Nat) : Ideal (Quat.order p) := Ideal.span {γ, (n : Quat.order p)}

theorem pair_kernel (act : Quat.order p →+* AddMonoid.End G) (γ : Quat.order p)
    (n : Nat) (P : G) :
    P ∈ kernel act (pair γ n) ↔ act γ P = 0 ∧ n • P = 0 := by
  rw [pair, generated]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    map_natCast]
  simp

end SQIsign.Deuring
