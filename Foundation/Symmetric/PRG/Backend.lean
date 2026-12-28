module

public import Foundation.Crypto.Logic.General.Backends
public import Foundation.Symmetric.PRG.Resource

/-!
# Execution backends for PRG encryption

Execution adapters for PRG encryption and the two masking branches.
-/

@[expose] public section

namespace CryptoLogic.General.Backends
open Foundation (Bits)
open Machine Foundation.Symmetric

/-- One-challenge native execution with the original all-challenge guarantee. -/
noncomputable def prgNativeObject (G : Generator) (time : Nat → Nat) :
    General.SecurityObject.{0, 0} system .native where
  goal := G.encryptionGoal
  execution := {
    Resources := Unit
    ExecutesWithin := fun F code _ => ∀ n (challenge : Bits (G.outputLength n)),
      Masking.HaltsWithin (.native code)
        (Masking.initial (.native code) (G.header n (F n))
          (F n).1.toList (F n).2.toList challenge.toList) (time n)
    Realizes := fun F A code _ => ∀ n (challenge : Bits (G.outputLength n)),
      Masking.output (.native code)
        (Masking.initial (.native code) (G.header n (F n))
          (F n).1.toList (F n).2.toList challenge.toList) (time n) = (A n challenge).map some }
  adversaries := G.nativeClass time
  represented := by
    intro F A ⟨W⟩
    exact ⟨W.program, (), W.halts, W.realizes⟩

/-- The same typed goal, now realized by the finite masking controller. -/
noncomputable def prgMaskingObject (G : Generator) (time : Nat → Nat) :
    General.SecurityObject.{0, 0} system .masking where
  goal := G.prgGoal
  execution := {
    Resources := Unit
    ExecutesWithin := fun F code _ => ∀ n (challenge : Bits (G.outputLength n)),
      Masking.HaltsWithin code
        (Masking.initial code (G.header n (F n))
          (F n).1.toList (F n).2.toList challenge.toList) (time n)
    Realizes := fun F A code _ => ∀ n (challenge : Bits (G.outputLength n)),
      Masking.output code
        (Masking.initial code (G.header n (F n))
          (F n).1.toList (F n).2.toList challenge.toList) (time n) = (A n challenge).map some }
  adversaries := G.challengeClass time
  represented := by
    intro F A ⟨W⟩
    exact ⟨W.code, (), W.halts, W.realizes⟩

namespace PRG

variable {G : Generator} {time : Nat → Nat}

def nativeWitness (W : G.NativeWitness time F A) : (prgNativeObject G time).Witness F A :=
  ⟨W.program, (), W.halts, W.realizes, ⟨W⟩⟩

def nativeOriginal (W : (prgNativeObject G time).Witness F A) : G.NativeWitness time F A :=
  ⟨W.code, W.executes, W.realizes⟩

def maskingWitness (W : G.ChallengeWitness time F A) : (prgMaskingObject G time).Witness F A :=
  ⟨W.code, (), W.halts, W.realizes, ⟨W⟩⟩

def maskingOriginal (W : (prgMaskingObject G time).Witness F A) : G.ChallengeWitness time F A :=
  ⟨W.code, W.executes, W.realizes⟩

@[simp] theorem nativeOriginal_witness (W : G.NativeWitness time F A) :
    nativeOriginal (nativeWitness W) = W := by cases W; rfl
@[simp] theorem maskingOriginal_witness (W : G.ChallengeWitness time F A) :
    maskingOriginal (maskingWitness W) = W := by cases W; rfl

/-- Adapter only: registration as a cryptographic inference is separate. -/
noncomputable def transform (G : Generator) (time : Nat → Nat) (side : Bool) :
    General.CertifiedTransform (prgNativeObject G time) (prgMaskingObject G
      (G.reductionTime time)) where
  transform := ⟨fun I => I, fun I A => G.reduce I side A⟩
  compiler := .primitive (.mask side)
  mapWitness := fun F A W => maskingWitness (G.mapWitness time side F A (nativeOriginal W))
  code_eq := by intros; rfl

end PRG
end CryptoLogic.General.Backends
