module

public import Foundation.Isogeny.SQIsign.Base.Group
public import Foundation.Isogeny.SQIsign.Change
public import Foundation.Isogeny.SQIsign.Key
public import Foundation.Isogeny.SQIsign.Period

/-!
# From a key map to public bytes and private challenge kernels

Track both the transported basis and the basis reconstructed from the
public hint. Their change of basis is determined by the two signed lifts.
No search for matrix entries is part of the theorem.
-/

@[expose] public section

namespace SQIsign.Key

open Isogeny Isogeny.Modulus Hints Wire Kani

variable {s : Parameters} [Modulus s.p] {k c d : Nat}

/-- Joint postcondition for the public bytes and the reduced private matrix. -/
def Issued (s : Parameters) [Modulus s.p] (A : Field.Curve s.p)
    (P : SIDH.Basis (Points A.val) (2 ^ (s.bits + 2))) : Prop :=
  ∃ (U : Triple s.p) (v : Hint) (B : SIDH.Basis (Points A.val) (2 ^ (s.bits + 2)))
      (m : Matrix (s.bits + 2)),
    toHint A.val (s.bits + 2) 0 = some (U, v) ∧
    read s ((publicKey s).write ((Field.representation s).put A, v)) = some (A, U) ∧
    Encodes U B ∧ act (P.p, P.q) m = (B.p, B.q) ∧
    (∀ n : Matrix (s.bits + 2), act (P.p, P.q) n = (B.p, B.q) → n = m) ∧
    Odd (det m).val ∧ act (B.p, B.q) (inverse m) = (P.p, P.q) ∧
    ∀ w : BitVec s.bits, addOrderOf (Challenge.generator B w) = 2 ^ s.bits ∧
      X ((2 ^ (s.bits - 1) : Nat) • Challenge.generator B w) ≠ 0 ∧
      AddSubgroup.zmultiples (evaluate (P.p, P.q) (store m) w) =
        AddSubgroup.zmultiples (Challenge.generator B w)

theorem issue (A : Field.Curve s.p) (M : Maximal A.val k c)
    (nz : A.val ≠ 0) (le : s.bits + 2 ≤ k + 1) (pos : 0 < s.bits)
    (witness : ∃ w, 0 < w ∧ w < s.p ∧ accepts A.val w = true)
    (P : SIDH.Basis (Points A.val) (2 ^ (s.bits + 2))) :
    Issued s A P := by
  obtain ⟨U, v, out, _⟩ := Hints.generate M nz le (t := 0) (by omega) witness
  obtain ⟨decode, B, cert, words⟩ := correct s A M nz le pos out
  obtain ⟨m, eq, unique⟩ := Kani.change P B
  obtain ⟨unit, inv⟩ := Kani.invertible P B eq
  refine ⟨U, v, B, m, out, decode, cert, eq, unique, unit, inv, fun w =>
    ⟨(words w).1, (words w).2, ?_⟩⟩
  exact kernel _ (bounded P) m B (.inl eq) w

/-- Alternative way of checking the quotient exponent from two independent
rational points. No count for the quotient curve is required. -/
theorem quotient_exponent {p : Nat} [Modulus p] {A : K p}
    (B : SIDH.Basis (Other A) (p + 1)) : ∀ U : Other A, (p + 1) • U = 0 := by
  have size := Torsion.card_of_basis (Hints.dual A).model.toAffine rfl rfl B
    (by rw [Modulus.order]; nlinarith [Nat.zero_le p])
  exact (Torsion.annihilator B size _).mpr dvd_rfl

/-- For a smooth coefficient obtained by a coprime key map, the count,
supersingularity and exponent follow from the starting basis certificates.
The quotient exponent and a successful candidate remain separate obligations. -/
theorem generate {T : Base.Data}
    {B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))}
    (v : Base.Verified s k c T B) (start : Base.Full (0 : K s.p))
    (pos : 0 < s.bits) (A : K s.p) (reg : A ^ 2 ≠ 4) (nz : A ≠ 0)
    (φ : Points (0 : K s.p) →+ Points A) (ψ : Points A →+ Points (0 : K s.p))
    (co : (s.p + 1).Coprime d) (dual : ∀ P, ψ (φ P) = d • P)
    (target : ∀ U : Other A, (s.p + 1) • U = 0)
    (witness : ∃ w, 0 < w ∧ w < s.p ∧ accepts A w = true) :
    ∃ ss : s.p ∣ affineCount A, Issued s ⟨A, reg, ss⟩
      (Torsion.push (Base.restrict B v.parameters.challenge) φ ψ
        (co.of_dvd_left (by
          rw [v.parameters.factor]
          exact dvd_mul_of_dvd_right (pow_dvd_pow 2 v.parameters.challenge) _)) dual) := by
  have full := start.image φ ψ co dual
  have h := v.parameters.challenge
  have m : Maximal A k c :=
    ⟨reg, full.card, full.kill, target, v.parameters.factor.trans (Nat.mul_comm _ _),
      v.parameters.odd, by omega⟩
  exact ⟨full.supersingular reg, issue _ m nz h pos witness _⟩

/-- The size condition is a small numerical inequality at each level. -/
theorem of_odd_degree {T : Base.Data} {b : Nat}
    {B : SIDH.Basis (Points (0 : K s.p)) (2 ^ (k + 1))}
    (v : Base.Verified s k c T B) (period : Base.Period c b) (small : 2 * c ≤ 2 ^ (k + 1))
    (pos : 0 < s.bits) (A : Field.Curve s.p) (nz : A.val ≠ 0)
    (φ : Points (0 : K s.p) →+ Points A.val) (ψ : Points A.val →+ Points (0 : K s.p))
    (odd : Odd d) (dual : ∀ P, ψ (φ P) = d • P)
    (target : ∀ U : Other A.val, (s.p + 1) • U = 0)
    (witness : ∃ w, 0 < w ∧ w < s.p ∧ accepts A.val w = true) :
    Issued s A (Base.transport (Base.restrict B v.parameters.challenge) φ ψ odd dual) := by
  have hp := v.parameters.prime.one_lt
  have limit : 2 * (s.p + 1) ≤ (2 ^ (k + 1)) ^ 2 := by
    rw [v.parameters.factor, ← Nat.mul_assoc, _root_.sq]
    exact Nat.mul_le_mul_right _ small
  have lower := Nat.mul_le_mul_left s.p limit
  have fact : s.p + 1 = 2 ^ (k + 1) * c :=
    v.parameters.factor.trans (Nat.mul_comm _ _)
  have pair := Base.transport B φ ψ odd dual
  have size := Base.maximal A.property.1 A.property.2 pair
    (by rw [fact]; exact dvd_mul_right _ _) (by nlinarith) (by nlinarith)
  have source : ∀ P : Points A.val, (s.p + 1) • P = 0 := by
    rw [fact] at size target ⊢
    exact Base.exponent_of_quotient period v.parameters.odd A.property.1 pair size target
  have le := v.parameters.challenge
  have M : Maximal A.val k c :=
    ⟨A.property.1, size, source, target, fact, v.parameters.odd, by omega⟩
  exact issue A M nz le pos witness _

end SQIsign.Key
