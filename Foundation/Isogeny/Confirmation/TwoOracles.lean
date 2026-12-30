module

public import Foundation.Isogeny.Hashed.Game

/-!
# Coherent access to two independent hash functions

Separate answer registers encode the tag and key hashes. The program is
constructed without either table. Interpreting tag access as a gate
preserves a common bound on the number of queries to the key hash.
-/

@[expose] public section

namespace Isogeny.Hashed

open QROM
open scoped Classical
noncomputable section

/-- Address, key response, tag response, private memory. -/
abbrev Register (I : Type) (b n : Nat) (W : Type) := Basis I b (BitVec n × W)

variable {I W R : Type} {b n : Nat} [Fintype I] [Fintype W]

/-- Reversible query to the second function. -/
def tagXor (T : I → BitVec n) (z : Register I b n W) : Register I b n W :=
  (z.1, z.2.1, z.2.2.1 ^^^ T z.1, z.2.2.2)

omit [Fintype I] [Fintype W] in
theorem twice (T : I → BitVec n) (z : Register I b n W) :
    tagXor T (tagXor T z) = z := by simp [tagXor, BitVec.xor_assoc]

omit [Fintype I] [Fintype W] in
/-- The two query gates commute on registers, preserving entanglement. -/
theorem commute (T : I → BitVec n) (H : I → BitVec b) (z : Register I b n W) :
    tagXor T (xor H z) = xor H (tagXor T z) := rfl

/-- Two hash oracles and an adaptive classical decryption port. -/
inductive Dual (I : Type) (b n : Nat) (W R : Type) [Fintype I] [Fintype W] : Type 1 where
  /-- Output a guess. -/
  | done (d : Bool)
  /-- An arbitrary private unitary. -/
  | gate (g : Gate (Register I b n W)) (k : Dual I b n W R)
  /-- Access the key hash. -/
  | key (k : Dual I b n W R)
  /-- Access the confirmation hash. -/
  | tag (k : Dual I b n W R)
  /-- Partial measurement and branching. -/
  | measure {Y : Type} [Fintype Y] (l : Register I b n W → Y) (k : Y → Dual I b n W R)
  /-- Classical private randomness. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → Dual I b n W R)
  /-- Request a decapsulation. -/
  | decaps (r : R) (k : Option (BitVec b) → Dual I b n W R)

namespace Dual

/-- Pathwise bounds for the two independent oracle ports. -/
def Within : Dual I b n W R → Nat → Nat → Prop
  | .done _, _, _ => True
  | .gate _ k, q, v => Within k q v
  | .key k, q, v => 0 < q ∧ Within k (q - 1) v
  | .tag k, q, v => 0 < v ∧ Within k q (v - 1)
  | @Dual.measure _ _ _ _ _ _ _ Y _ _ k, q, v => ∀ y : Y, Within (k y) q v
  | .draw _ k, q, v => ∀ y, Within (k y) q v
  | .decaps _ k, q, v => ∀ y, Within (k y) q v

variable (T : I → BitVec n) (dummy : R)

/-- Execute tag queries by the specified reversible XOR and forward key queries.
The dummy argument appears only in the ignored field of the final answer. -/
def interpret : Dual I b n W R → Decision I b (BitVec n × W) R
  | .done d => .submit dummy (d, none)
  | .gate g k => .gate g (interpret k)
  | .key k => .query (interpret k)
  | .tag k => .gate (permute ⟨tagXor T, tagXor T, twice T, twice T⟩) (interpret k)
  | @Dual.measure _ _ _ _ _ _ _ Y _ l k => .measure l fun y : Y => interpret (k y)
  | .draw μ k => .draw μ fun y => interpret (k y)
  | .decaps r k => .sign r fun z => interpret (k z.2)

theorem budget (p : Dual I b n W R) {q v : Nat} (hq : p.Within q v) :
    (p.interpret T dummy).Queries q := by
  induction p generalizing q v with
  | done => exact True.intro
  | gate _ _ ih => exact ih (v := v) hq
  | key _ ih => exact And.intro hq.1 (ih hq.2)
  | tag _ ih => exact ih hq.2
  | measure _ _ ih | draw _ _ ih => exact fun y => ih y (hq y)
  | decaps _ _ ih => exact fun z => ih z.2 (hq z.2)

end Dual
end
end Isogeny.Hashed
