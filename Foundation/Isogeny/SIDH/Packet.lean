module

public import Foundation.Isogeny.SIDH.Montgomery

/-!
# Honest public-key triples

The decoder can choose either lift of a valid triple. The choice does not
affect the cyclic kernel used by the private quotient.
-/

@[expose] public section

namespace SIDH

variable {V : Type} [AddCommGroup V] {n : Nat}

theorem Basis.second (B : Basis V n) : addOrderOf B.q = n := by
  apply Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr B.right)
  exact (B.independent 0 _ (by simp [addOrderOf_nsmul_eq_zero])).2

theorem Basis.diff (B : Basis V n) (h : 0 < n) : addOrderOf (B.p - B.q) = n := by
  have e : (n - 1) • B.q = -B.q := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_add_cancel h, B.right]
  simpa only [Basis.point, e, sub_eq_add_neg] using B.order (n - 1)

variable {F : Type} [Field F] {D : Geometry}

/-- Local x-coordinate laws for a normalized Montgomery model. The coordinate
field may contain the geometric points. Zero is reserved for exceptional inputs. -/
structure Model (D : Geometry) (F : Type) [Field F] where
  /-- Odd characteristic. -/
  odd : (2 : F) ≠ 0
  /-- The normalized Montgomery coefficient identifies the model. -/
  coeff : D.Curve ↪ F
  /-- X-coordinate, extended to the point at infinity. -/
  x : ∀ {E}, D.Point E → F
  /-- A point of order greater than two has nonzero abscissa. -/
  nonzero : ∀ {E} (p : D.Point E), 2 < addOrderOf p → x p ≠ 0
  /-- A nonexceptional fibre consists of a pair of opposite points. -/
  fibre : ∀ {E} (p q : D.Point E), x q ≠ 0 → x p = x q → p = q ∨ p = -q
  /-- The secant through p and -q meets the cubic above x(p-q). -/
  chord : ∀ {E} (p q : D.Point E), x p ≠ 0 → x q ≠ 0 → x p ≠ x q →
    Chord (coeff E) (x p) (x q) (x (p - q))

/-- The full points associated to an x-only public key. -/
structure Packet (D : Geometry) where
  /-- The public quotient curve. -/
  curve : D.Curve
  /-- Image of the first point of the other torsion basis. -/
  p : D.Point curve
  /-- Image of the second point. -/
  q : D.Point curve

namespace Model

variable (M : Model D F) {E : D.Curve}

/-- Only the three x-coordinates are transmitted. -/
def pack (r : Packet D) : Triple F := (M.x r.p, M.x r.q, M.x (r.p - r.q))

/-- Parse any lift of a validated triple on the recovered curve. -/
noncomputable def decode (t : Triple F) : Option (Packet D) := by
  classical
  exact if e : ∃ r, M.pack r = t ∧ cfpk t = some (M.coeff r.curve) then some e.choose else none

/-- On a valid key every choice of signs gives the same cyclic generator up to sign. -/
theorem decode_ok {p q : D.Point E} (a : M.x p ≠ 0) (b : M.x q ≠ 0)
    (c : M.x (p - q) ≠ 0) (ne : M.x p ≠ M.x q) (s : Nat) :
    ∃ u v : D.Point E, M.decode (M.pack ⟨E, p, q⟩) = some ⟨E, u, v⟩ ∧
      (u + s • v = p + s • q ∨ u + s • v = -(p + s • q)) := by
  classical
  let t := M.pack ⟨E, p, q⟩
  have recov : cfpk t = some (M.coeff E) :=
    recover M.odd ne a b c (M.chord p q a b ne)
  have e : ∃ r, M.pack r = t ∧ cfpk t = some (M.coeff r.curve) :=
    ⟨⟨E, p, q⟩, rfl, recov⟩
  have decoded : M.decode t = some e.choose := by rw [decode, dif_pos e]
  obtain ⟨r, hr, hd⟩ : ∃ r, (M.pack r = t ∧ cfpk t = some (M.coeff r.curve)) ∧
      M.decode t = some r := ⟨_, e.choose_spec, decoded⟩
  rcases r with ⟨L, u, v⟩
  have eq : L = E := M.coeff.injective (Option.some.inj (hr.2.symm.trans recov))
  subst L
  refine ⟨u, v, hd, ?_⟩
  have same := hr.1
  simp only [t, pack, Prod.mk.injEq] at same
  rcases simultaneous (M.fibre u p a same.1) (M.fibre v q b same.2.1)
    (M.fibre (u - v) (p - q) c same.2.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (by simp [add_comm])

/-- Opposite torsion survives the prime-power quotient, so the public-key
parser has no failures on the entire honest support. -/
theorem read {f : D.Arrow E} {p : D.Point E} (hf : Cyclic f.push p)
    (B : Basis (D.Point E) n) (large : 2 < n) (co : Nat.Coprime n (addOrderOf p)) (s : Nat) :
    ∃ u v : D.Point f.target,
      M.decode (M.pack ⟨f.target, f.push B.p, f.push B.q⟩) = some ⟨f.target, u, v⟩ ∧
      (u + s • v = f.push (B.point s) ∨ u + s • v = -f.push (B.point s)) := by
  have ord (r : D.Point E) (hr : addOrderOf r = n) : 2 < addOrderOf (f.push r) := by
    rw [coprime hf (by rwa [hr]), hr]
    exact large
  have a := M.nonzero _ (ord B.p (by simpa [Basis.point] using B.order 0))
  have b := M.nonzero _ (ord B.q B.second)
  have minus : 2 < addOrderOf (f.push B.p - f.push B.q) := by
    rw [← map_sub]
    exact ord _ (B.diff (by omega))
  have plus : 2 < addOrderOf (f.push B.p + f.push B.q) := by
    rw [← map_add]
    exact ord _ (by simpa [Basis.point] using B.order 1)
  have ne : M.x (f.push B.p) ≠ M.x (f.push B.q) := by
    intro h
    rcases M.fibre _ _ b h with e | e
    · simp [e] at minus
    · simp [e] at plus
  simpa only [Basis.point, map_add, map_nsmul] using
    M.decode_ok a b (M.nonzero _ minus) ne s

end Model
end SIDH
