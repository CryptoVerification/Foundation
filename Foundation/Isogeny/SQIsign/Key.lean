module

public import Foundation.Isogeny.SQIsign.Hints
public import Foundation.Isogeny.SQIsign.Encoding
public import Foundation.Isogeny.SQIsign.Matrix

/-!
# Public-key hints and the secret basis matrix in Algorithm 3.22

Start after the key curve and the transported basis have been computed.
The public-key bytes recover the challenge basis. The reduced secret matrix
recovers the same kernel up to simultaneous negation.
-/

@[expose] public section

namespace SQIsign.Key

open Isogeny Isogeny.Modulus Hints Wire Kani

variable {G : Type} [AddCommGroup G] {e : Nat}

/-- Secret storage drops exactly two bits per entry before normalization. -/
def store (m : Matrix (e + 2)) : Matrix e :=
  normalize (fun i => BitVec.ofNat e (m i).toNat)

/-- Lower from the transported public precision to the secret precision. -/
theorem reduce (P : G × G) (hp : Bounded (e + 2) P) (m : Matrix (e + 2)) :
    act ((4 : Nat) • P) (store m) = (4 : Nat) • act P m ∨
      act ((4 : Nat) • P) (store m) = -((4 : Nat) • act P m) := by
  have h : Bounded e ((4 : Nat) • P) := by
    rw [Bounded, ← mul_smul, show 2 ^ e * 4 = 2 ^ (e + 2) from (pow_add 2 e 2).symm]
    exact hp
  have a : (2 ^ e : Nat) • ((4 : Nat) • P.1) = 0 := congrArg Prod.fst h
  have b : (2 ^ e : Nat) • ((4 : Nat) • P.2) = 0 := congrArg Prod.snd h
  have eq : act ((4 : Nat) • P) (fun i => BitVec.ofNat e (m i).toNat) =
      (4 : Nat) • act P m := by
    simp only [act, Prod.smul_fst, Prod.smul_snd, BitVec.toNat_ofNat,
      Torsion.reduce_scalar a, Torsion.reduce_scalar b]
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm (4 : Nat)]
  have z := normalize_act _ (fun i => BitVec.ofNat e (m i).toNat) h
  rw [eq] at z
  exact z

/-- The secret computation with the stored matrix and public challenge. -/
def evaluate (P : G × G) (m : Matrix e) (c : BitVec e) :=
  let z := act ((4 : Nat) • P) m
  z.1 + c.toNat • z.2

theorem agree (P : G × G) (hp : Bounded (e + 2) P) (m : Matrix (e + 2))
    (B : SIDH.Basis G (2 ^ (e + 2))) (eq : act P m = (B.p, B.q) ∨ act P m = -(B.p, B.q))
    (c : BitVec e) :
    evaluate P (store m) c = Challenge.generator B c ∨
    evaluate P (store m) c = -Challenge.generator B c := by
  rcases reduce P hp m with h | h <;> rcases eq with k | k <;>
    simp only [evaluate, h, k, smul_neg, neg_neg, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, Challenge.generator, SIDH.Basis.point, smul_add,
      smul_comm (4 : Nat), ← neg_add] <;> simp

/-- Both calculations generate exactly the same subgroup, regardless of
the sign of the change-of-basis matrix or of its compressed form. -/
theorem kernel (P : G × G) (hp : Bounded (e + 2) P) (m : Matrix (e + 2))
    (B : SIDH.Basis G (2 ^ (e + 2))) (eq : act P m = (B.p, B.q) ∨ act P m = -(B.p, B.q))
    (c : BitVec e) :
    AddSubgroup.zmultiples (evaluate P (store m) c) =
      AddSubgroup.zmultiples (Challenge.generator B c) := by
  rcases agree P hp m B eq c with h | h
  · rw [h]
  · rw [h]
    ext x
    simp only [AddSubgroup.mem_zmultiples_iff]
    constructor <;> rintro ⟨a, rfl⟩ <;> exact ⟨-a, by simp⟩

variable (s : Parameters) [Modulus s.p]

/-- Recover the coefficient and recompute the triple from the public key.
This is the mathematical curve-membership check on honest inputs. -/
noncomputable def read (b : Bytes) : Option (Field.Curve s.p × Triple s.p) := do
  let (a, h) ← (publicKey s).decode b
  let A ← (Field.representation s).get a
  let V ← fromHint A.val (s.bits + 2) h
  return (A, V)

/-- The actual public key and all its challenge words. -/
theorem correct (A : Field.Curve s.p) {k c : Nat} (M : Maximal A.val k c)
    (nz : A.val ≠ 0) (le : s.bits + 2 ≤ k + 1) (pos : 0 < s.bits)
    {U : Triple s.p} {v : Hint} (out : toHint A.val (s.bits + 2) 0 = some (U, v)) :
    read s ((publicKey s).write ((Field.representation s).put A, v)) = some (A, U) ∧
    ∃ B : SIDH.Basis (Points A.val) (2 ^ (s.bits + 2)), Encodes U B ∧
      ∀ w : BitVec s.bits, addOrderOf (Challenge.generator B w) = 2 ^ s.bits ∧
        X ((2 ^ (s.bits - 1) : Nat) • Challenge.generator B w) ≠ 0 := by
  obtain ⟨V, direct, _, ⟨B, _, cert, _⟩, same⟩ := Hints.correct M nz le (by omega) out
  obtain rfl := same rfl
  change fromHint A.val (s.bits + 2) v = some U at direct
  refine ⟨?_, B, cert.encodes, fun w => Hints.challenge cert w pos⟩
  let x := ((Field.representation s).put A, v)
  have ok := ((publicKey s).decode_iff ((publicKey s).write x) x).mpr rfl
  unfold read
  rw [ok]
  simp [x, Representation.get_put, direct]

end SQIsign.Key
