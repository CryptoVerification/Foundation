module

public import Foundation.Isogeny.SIDH.Quotient

/-!
# The coprime quotient square

Use descent twice to construct the comparison map. Its kernel is trivial
by the explicit joint-kernel calculation, and every point has a preimage.
-/

@[expose] public section

namespace SIDH.Geometry

variable {D : Geometry} {E : D.Curve} {p q : D.Point E}
  {f u : D.Arrow E} {g : D.Arrow f.target} {v : D.Arrow u.target}

/-- Quotienting by either representative of the x-coordinate gives the
same descent property. -/
theorem Quotient.neg (a : Quotient f p) : Quotient f (-p) where
  good := a.good
  onto := a.onto
  kernel := a.kernel.neg
  descend k hk e := a.descend k hk (by simpa using e)

/-- The quotient square commutes up to equality of j-invariants. -/
theorem square (a : Quotient f p) (b : Quotient g (f.push q))
    (c : Quotient u q) (d : Quotient v (u.push p)) :
    D.j g.target = D.j v.target := by
  let left := g.push.comp f.push
  let right := v.push.comp u.push
  have eql (z : D.Point E) : left z = 0 ↔ right z = 0 := by
    rw [show left z = _ from AddMonoidHom.comp_apply _ _ _,
      show right z = _ from AddMonoidHom.comp_apply _ _ _,
      joint a.kernel b.kernel, joint c.kernel d.kernel]
    constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨n, m, add_comm _ _⟩
  have kp : right p = 0 := d.kernel.kill
  have kq : right q = 0 := by simp [right, c.kernel.kill]
  obtain ⟨h, hh, he⟩ := a.descend right (D.compose _ _ c.good d.good) kp
  have k : h (f.push q) = 0 := by rw [← AddMonoidHom.comp_apply, he, kq]
  obtain ⟨j, hj, je⟩ := b.descend h hh k
  have comm (z : D.Point E) : j (left z) = right z := by
    change j (g.push (f.push z)) = _
    rw [← AddMonoidHom.comp_apply, je, ← AddMonoidHom.comp_apply, he]
  apply D.invariant j hj
  constructor
  · intro x y e
    obtain ⟨z, hz⟩ := (b.onto.comp a.onto) (x - y)
    change left z = x - y at hz
    have hr : right z = 0 := by rw [← comm, hz, map_sub, e, sub_self]
    exact sub_eq_zero.mp (hz.symm.trans ((eql z).mpr hr))
  · intro x
    obtain ⟨z, hz⟩ := (d.onto.comp c.onto) x
    exact ⟨left z, (comm z).trans hz⟩

namespace Backend

variable (B : D.Backend)

/-- The x-only chain may use either sign of the generator. -/
theorem signed {l e : Nat} (hl : l.Prime) (order : addOrderOf p = l ^ e)
    {r : D.Point E} (sign : r = p ∨ r = -p) : Quotient (B.chain l e r) p := by
  rcases sign with rfl | rfl
  · exact B.quotient hl e _ order
  · have h := B.quotient hl e (-p) (by rwa [addOrderOf_neg])
    simpa only [neg_neg] using h.neg

/-- Two prime-power chains, even when their second stages use opposite signs. -/
theorem exchange {l m i j : Nat} (hl : l.Prime) (hm : m.Prime)
    (co : Nat.Coprime (l ^ i) (m ^ j))
    (a : Quotient f p) (c : Quotient u q)
    (hp : addOrderOf p = l ^ i) (hq : addOrderOf q = m ^ j)
    {r : D.Point f.target} {s : D.Point u.target}
    (hr : r = f.push q ∨ r = -f.push q) (hs : s = u.push p ∨ s = -u.push p) :
    D.j (B.chain m j r).target = D.j (B.chain l i s).target := by
  have h : Nat.Coprime (addOrderOf p) (addOrderOf q) := by rwa [hp, hq]
  exact square a (B.signed hm ((coprime a.kernel h.symm).trans hq) hr)
    c (B.signed hl ((coprime c.kernel h).trans hp) hs)

end Backend
end SIDH.Geometry
