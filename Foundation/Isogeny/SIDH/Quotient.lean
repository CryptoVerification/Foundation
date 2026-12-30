module

public import Foundation.Isogeny.SIDH.Kernel

/-!
# Prime quotient interfaces and their composition

Use geometric points. In particular no surjectivity on rational points over
a fixed finite field is postulated. A quotient by a single prime-order
point is the only geometric construction required by the tower.
-/

@[expose] public section

namespace SIDH

/-- Geometric points and separable isogenies. -/
structure Geometry where
  /-- Models of curves. -/
  Curve : Type
  /-- Points over an algebraic closure. -/
  Point : Curve → Type
  /-- The point group. -/
  group : ∀ E, AddCommGroup (Point E)
  /-- Values of the j-invariant. -/
  Value : Type
  /-- The curve invariant used in the shared secret. -/
  j : Curve → Value
  /-- Which group homomorphisms are induced by separable isogenies. -/
  good : letI := group; {E F : Curve} → (Point E →+ Point F) → Prop
  /-- The identity is separable. -/
  ident : letI := group; ∀ E, good (AddMonoidHom.id (Point E))
  /-- Composition preserves separability. -/
  compose : letI := group; ∀ {E F K} (f : Point E →+ Point F) (g : Point F →+ Point K),
    good f → good g → good (g.comp f)
  /-- A separable isogeny bijective on geometric points preserves j. -/
  invariant : letI := group; ∀ {E F} (f : Point E →+ Point F),
    good f → Function.Bijective f → j E = j F

attribute [instance] Geometry.group

namespace Geometry

variable (D : Geometry)

/-- A quotient of E with an explicit map on points. -/
structure Arrow (E : D.Curve) where
  /-- Target curve. -/
  target : D.Curve
  /-- Map on geometric points. -/
  push : D.Point E →+ D.Point target

variable {D} {E : D.Curve}

/-- Composite quotients map each point in the indicated order. -/
def Arrow.thenMap (f : D.Arrow E) (g : D.Arrow f.target) : D.Arrow E :=
  ⟨g.target, g.push.comp f.push⟩

/-- A cyclic quotient has the indicated kernel and admits descent. -/
structure Quotient (f : D.Arrow E) (p : D.Point E) : Prop where
  /-- Geometric realization. -/
  good : D.good f.push
  /-- Surjectivity on geometric points. -/
  onto : Function.Surjective f.push
  /-- Exact kernel. -/
  kernel : Cyclic f.push p
  /-- Every separable map killing p factors through this quotient. -/
  descend : ∀ {F : D.Curve} (g : D.Point E →+ D.Point F), D.good g → g p = 0 →
    ∃ h : D.Point f.target →+ D.Point F, D.good h ∧ h.comp f.push = g

namespace Quotient

variable {f : D.Arrow E} {g : D.Arrow f.target} {p : D.Point E}

theorem trivial (hp : p = 0) :
    Quotient (D := D) (E := E) ⟨E, AddMonoidHom.id _⟩ p where
  good := D.ident E
  onto := Function.surjective_id
  kernel z := by simp [hp]
  descend g h _ := ⟨g, h, rfl⟩

theorem layer {n : Nat} (hf : Quotient f (n • p)) (hg : Quotient g (f.push p)) :
    Quotient (f.thenMap g) p where
  good := D.compose _ _ hf.good hg.good
  onto := hg.onto.comp hf.onto
  kernel := SIDH.layer hf.kernel hg.kernel
  descend k hk kill := by
    obtain ⟨u, hu, rfl⟩ := hf.descend k hk (by rw [map_nsmul, kill, smul_zero])
    obtain ⟨v, hv, e⟩ := hg.descend u hu kill
    exact ⟨v, hv, by rw [← e]; rfl⟩

/-- The next generator has exact order n after a prime quotient. -/
theorem remaining {n l : Nat} (hf : Quotient f (n • p))
    (order : addOrderOf p = n * l) (hl : 0 < l) :
    addOrderOf (f.push p) = n := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, hf.kernel.kill]
  · have h : f.push (addOrderOf (f.push p) • p) = 0 := by
      rw [map_nsmul, addOrderOf_nsmul_eq_zero]
    obtain ⟨a, ha⟩ := (hf.kernel _).mp h
    have e : (addOrderOf (f.push p) * l) • p = 0 := by
      rw [mul_comm, mul_smul, ha, smul_comm l a, ← mul_smul, mul_comm, ← order,
        addOrderOf_nsmul_eq_zero, smul_zero]
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, order] at e
    exact Nat.dvd_of_mul_dvd_mul_right hl e

end Quotient

/-- One construction and one local universal property for prime-degree kernels. -/
structure Backend (D : Geometry) where
  /-- One isogeny step. Invalid inputs have unspecified behavior. -/
  step : ∀ {E}, Nat → D.Point E → D.Arrow E
  /-- Only prime-order inputs require a certificate. -/
  prime : ∀ {E} {l : Nat} (p : D.Point E), l.Prime → addOrderOf p = l →
    Quotient (step l p) p

namespace Backend

variable (B : D.Backend)

/-- The unoptimized specification loop, carrying the image of the generator. -/
def chain (l : Nat) : ∀ {E : D.Curve}, Nat → D.Point E → D.Arrow E
  | E, 0, _ => ⟨E, AddMonoidHom.id _⟩
  | _, e + 1, p =>
    let f := B.step l (l ^ e • p)
    f.thenMap (chain l e (f.push p))

/-- Each layer takes a prime-order point, and the full chain has the cyclic
kernel of the original generator, with a derived universal property. -/
theorem quotient {l : Nat} (hl : l.Prime) (e : Nat) (p : D.Point E)
    (order : addOrderOf p = l ^ e) : Quotient (B.chain l e p) p := by
  induction e generalizing E with
  | zero =>
    have h := addOrderOf_nsmul_eq_zero p
    rw [order, pow_zero, one_smul] at h
    rw [chain]
    exact Quotient.trivial h
  | succ e ih =>
    rw [pow_succ] at order
    have hp : 0 < l ^ e := pow_pos hl.pos _
    have div : l ^ e ∣ addOrderOf p := order.symm ▸ dvd_mul_right _ _
    have left := B.prime (l ^ e • p) hl (by
      rw [addOrderOf_nsmul_of_dvd hp.ne' div, order, Nat.mul_div_cancel_left _ hp])
    rw [chain]
    exact left.layer (ih _ (left.remaining order hl.pos))

end Backend
end Geometry
end SIDH
