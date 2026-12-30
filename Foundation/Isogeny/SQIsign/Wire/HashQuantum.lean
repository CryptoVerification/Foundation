module

public import Foundation.Isogeny.SQIsign.Wire.HashRegister

/-!
# QROM bound on the entire bounded byte register

The coherent oracle uses the raw strings of Algorithm 3.3. A query does not
need to have a valid prefix. Only classical signing and verification form
honest addresses.
-/

@[expose] public section

namespace SQIsign.Wire

open QROM Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

/-- Coherent access to all strings up to the address length limit. -/
abbrev HashQuantum (S : Suite) (n : Nat) (W : Type) [Fintype W] :=
  QROM.Program (Address S.params n) S.params.bits W (Block n) Bytes

namespace Interface

variable {S : Suite} {n : Nat} (I : Interface S)

/-- Classical wire signer at one fixed function on the full register. -/
def signer (x : S.Key) (w : S.Secret) (H : Address S.params n → S.Challenge)
    (m : Block n) : PMF Bytes :=
  ((S.sign x w m).run (H ∘ I.location x)).map I.encode

/-- Byte verification under the same function as signing. -/
def check (x : S.Key) (H : Address S.params n → S.Challenge)
    (m : Block n) (b : Bytes) : Bool :=
  I.verdict x (H ∘ I.location x) m b

/-- In the identification experiment, both the measured address and
the independently supplied challenge must match the candidate. -/
def opening (x : S.Key) (i : Address S.params n) (c : S.Challenge)
    (m : Block n) (b : Bytes) : Bool :=
  let σ := I.candidate x b
  decide ((S.recover x σ).map (fun a => I.location x (a, m)) = some i ∧ σ.1 = c)

theorem opening_unique (x : S.Key) (c : S.Challenge) (m : Block n) (b : Bytes)
    (i j : Address S.params n) (hi : I.opening x i c m b = true)
    (hj : I.opening x j c m b = true) : i = j :=
  Option.some.inj ((of_decide_eq_true hi).1.symm.trans (of_decide_eq_true hj).1)

theorem opening_target (x : S.Key) (i : Address S.params n) (c : S.Challenge)
    (m : Block n) (b : Bytes) (h : I.opening x i c m b = true) :
    m = target (S := S) i := by
  obtain ⟨e, _⟩ := of_decide_eq_true h
  cases hr : S.recover x (I.candidate x b) <;> simp [hr] at e
  rw [← e, I.target_location]

/-- Changing one address cannot affect the signer on a different suffix. -/
theorem signer_local (x : S.Key) (w : S.Secret)
    (H H' : Address S.params n → S.Challenge) (i : Address S.params n)
    (same : ∀ j, j ≠ i → H j = H' j) (m : Block n) (hm : m ≠ target (S := S) i) :
    I.signer x w H m = I.signer x w H' m := by
  have e (a : S.Curve) : H (I.location x (a, m)) = H' (I.location x (a, m)) :=
    same _ fun eq => hm (by rw [← eq, I.target_location])
  simp only [signer, Suite.sign, Query.run, Function.comp_apply, e]

/-- The only contributing address is the complete encoded honest hash input. -/
theorem opening_sum (x : S.Key) (H : Address S.params n → S.Challenge)
    (m : Block n) (b : Bytes) :
    (∑ i, if I.opening x i (H i) m b then (1 : ℝ≥0∞) else 0) =
      if I.check x H m b then 1 else 0 := by
  rw [check, I.verdict_eq]
  cases he : S.recover x (I.candidate x b) with
  | none => simp [opening, Suite.verdict, he]
  | some a =>
    rw [Finset.sum_eq_single (I.location x (a, m))]
    · simp [opening, Suite.verdict, he]
    · intro j _ ne
      simp [opening, he, Ne.symm ne]
    · simp

variable {W : Type} [Fintype W]

/-- Average EUF-CMA success for classical byte signatures and coherent byte inputs. -/
def hashQuantumWin (idle : Basis (Address S.params n) S.params.bits W)
    (A : Bytes → HashQuantum S n W) : ℝ≥0∞ :=
  mean S.keygen fun k => mean (uniform (Address S.params n → S.Challenge)) fun H =>
    Program.score H (I.signer k.1 k.2 H) (I.check k.1 H) (A (I.key k.1)) [] (ket idle)

/-- Identification experiment on the same address register, with classical signing. -/
def hashIdentificationWin (idle : Basis (Address S.params n) S.params.bits W)
    (A : Bytes → HashQuantum S n W) (q : Nat) : ℝ≥0∞ :=
  mean S.keygen fun k => (A (I.key k.1)).identify (I.signer k.1 k.2)
    (I.opening k.1) q (ket idle)

theorem hashIdentification_le_one (idle : Basis (Address S.params n) S.params.bits W)
    (A : Bytes → HashQuantum S n W) (q : Nat)
    (budget : ∀ x, (A (I.key x)).Queries q) :
    I.hashIdentificationWin idle A q ≤ 1 := by
  unfold hashIdentificationWin
  rw [← mean_const S.keygen 1]
  apply mean_mono
  intro k
  exact (Program.identify_le _ _ (I.opening_unique k.1) _ q (budget k.1) _).trans
    (mass_ket idle).le

/-- The quadratic QROM loss on arbitrary superpositions of byte strings,
including inputs with other keys, invalid encodings and unrelated prefixes. -/
theorem hash_quantum_bound (idle : Basis (Address S.params n) S.params.bits W)
    (A : Bytes → HashQuantum S n W) (q : Nat)
    (budget : ∀ x, (A (I.key x)).Queries q) :
    I.hashQuantumWin idle A ≤ (((2 * q + 1) ^ 2 : Nat) : ℝ≥0∞) *
      I.hashIdentificationWin idle A q := by
  unfold hashQuantumWin hashIdentificationWin
  rw [QROM.scale]
  apply mean_mono
  intro k
  exact Program.reduction (I.signer k.1 k.2) (I.opening k.1) (target (S := S))
    (I.check k.1) (I.opening_sum k.1) (I.opening_target k.1) (I.signer_local k.1 k.2)
    _ _ (budget k.1) _

end Interface
end
end SQIsign.Wire
