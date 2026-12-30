module

public import Foundation.Isogeny.SQIsign.Inverse

/-!
# Transport of geometric point quotients across Algorithm 4.79

For J = I conjugate(β)/n we prove J β = m I. Comparing two maps out
of the same group then gives a canonical equivalence of additive
quotients. This step does not assume an isomorphism of curve models.
-/

@[expose] public section

namespace SQIsign.Deuring

open Isogeny Quat

variable {p n m : Nat} [Modulus p] {x y : ℤ} {β : order p}

theorem translate (ok : valid p n x y) (hb : β ∈ inert p n x y)
    (hn : 0 < n) (hm : 0 < m) (out : Presented (pair (bar β) m) m)
    (h : norm p β.val = (n : ℚ) * m)
    (w : order p) :
    (∃ z ∈ pair (bar β) m, z * β = w) ↔ (∃ a ∈ inert p n x y, m • a = w) := by
  have eq (z a : order p) (e : a * bar β = n • z) : z * β = m • a := by
    apply cancel hn
    rw [← smul_mul_assoc, ← e, mul_assoc, (scalar_norm β (n*m) (by simpa using h)).1,
      ← Nat.cast_comm, ← nsmul_eq_mul, mul_smul]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,e⟩ := (equivalent_inert hb hn hm out h z).mp hz
    exact ⟨a,ha,(eq z a e).symm⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨z,e⟩ := divisible (generator_divides ok) ha hb
    exact ⟨z, (equivalent_inert hb hn hm out h z).mpr ⟨a,ha,e⟩, eq z a e⟩

variable {G : Type} [AddCommGroup G] (ρ : order p →+* AddMonoid.End G)

/-- This equality holds on all points, including m-torsion. -/
theorem kernel_translate (ok : valid p n x y) (hb : β ∈ inert p n x y)
    (hn : 0 < n) (hm : 0 < m) (out : Presented (pair (bar β) m) m)
    (h : norm p β.val = (n : ℚ) * m) (P : G) :
    m • P ∈ kernel ρ (inert p n x y) ↔ ρ β P ∈ kernel ρ (pair (bar β) m) := by
  have step (z a : order p) (e : z * β = m • a) :
      ρ z (ρ β P) = ρ a (m • P) := by
    change (ρ z * ρ β) P = _
    rw [← map_mul, e, map_nsmul, map_nsmul]
    rfl
  constructor
  · intro k z hz
    obtain ⟨a,ha,e⟩ := (translate ok hb hn hm out h _).mp ⟨z,hz,rfl⟩
    exact (step z a e.symm).trans (k a ha)
  · intro k a ha
    obtain ⟨z,hz,e⟩ := (translate ok hb hn hm out h _).mpr ⟨a,ha,rfl⟩
    exact (step z a e).symm.trans (k z hz)

private theorem align {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : G →+ X) (g : G →+ Y) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (same : ∀ P, f P = 0 ↔ g P = 0) :
    ∃! E : X ≃+ Y, ∀ P, E (f P) = g P := by
  have eq : f.ker = g.ker := by ext P; exact same P
  let u := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  let v := QuotientAddGroup.quotientKerEquivOfSurjective g hg
  let E := u.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq eq).trans v)
  have spec (P : G) : E (f P) = g P := by
    change E (u (QuotientAddGroup.mk' f.ker P)) = _
    rw [show E = u.symm.trans _ from rfl, AddEquiv.trans_apply, u.symm_apply_apply]
    rfl
  refine ⟨E,spec,?_⟩
  intro D hd
  ext Q
  obtain ⟨P,rfl⟩ := hf Q
  exact (hd P).trans (spec P).symm

theorem transport (ok : valid p n x y) (hb : β ∈ inert p n x y)
    (hn : 0 < n) (hm : 0 < m) (out : Presented (pair (bar β) m) m)
    (h : norm p β.val = (n : ℚ) * m)
    (divide : Function.Surjective fun P : G => (n*m) • P) :
    let I := kernel ρ (inert p n x y)
    let J := kernel ρ (pair (bar β) m)
    ∃! E : G ⧸ I ≃+ G ⧸ J, ∀ P,
      E (QuotientAddGroup.mk' I (m • P)) = QuotientAddGroup.mk' J (ρ β P) := by
  intro I J
  let f := (QuotientAddGroup.mk' I).comp (nsmulAddMonoidHom (α := G) m)
  let g := (QuotientAddGroup.mk' J).comp (ρ β)
  apply align f g
  · intro Q
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective I Q
    obtain ⟨T,rfl⟩ := divide P
    exact ⟨n • T, by change _ = QuotientAddGroup.mk' I ((n*m) • T); rw [Nat.mul_comm, mul_smul]; rfl⟩
  · intro Q
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk'_surjective J Q
    obtain ⟨T,rfl⟩ := divide P
    refine ⟨ρ (bar β) T, ?_⟩
    change QuotientAddGroup.mk' J ((ρ β * ρ (bar β)) T) = QuotientAddGroup.mk' J ((n*m) • T)
    rw [← map_mul, (scalar_norm β (n*m) (by simpa using h)).2, map_natCast]
    simp [mul_smul]
  · intro P
    change QuotientAddGroup.mk' I (m • P) = 0 ↔ QuotientAddGroup.mk' J (ρ β P) = 0
    rw [← AddMonoidHom.mem_ker, ← AddMonoidHom.mem_ker,
      QuotientAddGroup.ker_mk', QuotientAddGroup.ker_mk']
    exact kernel_translate ρ ok hb hn hm out h P

end SQIsign.Deuring
