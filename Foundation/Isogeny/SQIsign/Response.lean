module

public import Foundation.Isogeny.SQIsign.Change
public import Foundation.Isogeny.SQIsign.Arithmetic

/-!
# Response matrices from independent bases

A bound on the two-torsion and the three input bases suffice to produce
both matrices of the response. The construction is existential and
does not assume the inverse or either change-of-basis equation.
-/

@[expose] public section

namespace SQIsign

open Isogeny

namespace Kani

variable {C A B T : Type} [AddCommGroup C] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] {e q d : Nat}

private theorem mapped (f : A →+ C) (P : SIDH.Basis A (2 ^ e)) (m : Matrix e) :
    Bounded e (act (along f (P.p, P.q)) m) := by
  rw [← natural]
  apply Prod.ext <;>
    simp [along, act, ← map_nsmul, smul_add, smul_comm (2 ^ e : Nat) _,
      P.left, P.right]

/-- The first matrix expresses the auxiliary image. Expressing the
transformed dual image in the challenge basis supplies the second. -/
theorem pack (K : Diamond C A B T q d)
    (rc : Torsion.RankTwo C 2) (ra : Torsion.RankTwo A 2) (rb : Torsion.RankTwo B 2)
    (X : SIDH.Basis C (2 ^ (e + 2))) (P : SIDH.Basis A (2 ^ (e + 2)))
    (Y : SIDH.Basis B (2 ^ (e + 2))) :
    ∃ m, Nonempty (Packing K e (X.p, X.q) (Y.p, Y.q) m) := by
  obtain ⟨u, hu, _⟩ := express rb Y (K.ψ.map P.p) (K.ψ.map P.q)
    (by rw [← map_nsmul, P.left, map_zero]) (by rw [← map_nsmul, P.right, map_zero])
  let Z := act (along K.φ.dual (P.p, P.q)) (inverse u)
  have hZ : Bounded (e + 2) Z := mapped _ P _
  obtain ⟨m, hm, _⟩ := express rc X Z.1 Z.2 (congrArg Prod.fst hZ) (congrArg Prod.snd hZ)
  exact ⟨m, ⟨⟨(P.p, P.q), full ra P, bounded X, u, bounded Y, P.independent,
    .inl hu, .inl hm⟩⟩⟩

end Kani

namespace Arithmetic

open Kani

variable {S : Suite} (R : Arithmetic S)

/-- Once the diagram and the two honest hints are fixed, a payload
exists for which every packed challenge recovers the commitment. -/
theorem payload (split : R.Splitting) {x a y t : S.Curve} {q d : Nat}
    (K : Diamond (R.Points x) (R.Points a) (R.Points y) (R.Points t) q d)
    (first : R.edge K.φ) (second : R.edge K.ψ) (third : R.edge K.α) (fourth : R.edge K.β)
    (odd : Odd q) (short : q < 2 ^ (S.params.exponent - 1))
    (sum : q + d = 2 ^ S.params.exponent)
    (rx : Torsion.RankTwo (R.Points x) 2) (ra : Torsion.RankTwo (R.Points a) 2)
    (ry : Torsion.RankTwo (R.Points y) 2)
    (X : SIDH.Basis (R.Points x) (2 ^ (S.params.exponent + 2)))
    (P : SIDH.Basis (R.Points a) (2 ^ (S.params.exponent + 2)))
    (Y : SIDH.Basis (R.Points y) (2 ^ (S.params.exponent + 2)))
    (hx hy : S.BasisHint) (cx : R.read x hx = (X.p, X.q)) (cy : R.read y hy = (Y.p, Y.q)) :
    ∃ m, ∀ c, S.kani x (S.pack c ⟨y, m, hy, hx⟩).2 = some a := by
  obtain ⟨m, ⟨pack⟩⟩ := Kani.pack K rx ra ry X P Y
  refine ⟨m, R.recover split x a ⟨y, m, hy, hx⟩
    ⟨t, q, d, K, first, second, third, fourth, odd, short, sum, ?_⟩⟩
  change Packing K _ (R.read x hx) (R.read y hy) m
  rw [cx, cy]
  exact pack

end Arithmetic
end SQIsign
