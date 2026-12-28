module

public import Foundation.Crypto.Meta.General.TerminalExtraction
public import Foundation.Symmetric.OneTimePad.Native

/-!
# The terminal experiment for a one-time pad

The closed, one-time experiment exposes only the ciphertext. The same
observer, public message pair and time budget are used in both worlds.
-/

@[expose] public section

namespace Foundation.Symmetric.OneTimePad.Terminal

open Foundation.Probability Crypto.Terminal
open CryptoLogic.General CryptoLogic.General.Backends
open scoped ENNReal

variable (length time : Nat → Nat) (F : InstanceFamily (Native.generator length).encryptionGoal)

/-- The nullary premise is justified by equality of the two observed
distributions for a fresh uniform pad. -/
noncomputable def observation : Exact (Native.generator length).encryptionGoal F where
  observe A b n := ((Native.generator length).ciphertext n
    ((Native.generator length).message (F n) b)).bind (A n)
  gap _ _ := rfl
  equal A n := by
    rw [Generator.ciphertext_eq_encrypt, Generator.ciphertext_eq_encrypt]
    exact OneTimePad.perfect_secrecy (F n).1 (F n).2 (A n)

theorem advantage_zero (A n) :
    advantageProfile (Native.generator length).encryptionGoal F A n = 0 :=
  (observation length F).zero A n

noncomputable def experiment : Experiment system Kind.native :=
  ⟨prgNativeObject (Native.generator length) time, F⟩

/-- Feed the output of the finite generation/encryption program into the
finite observer. A timeout at either stage is represented by `none`. -/
noncomputable def actual (code : Machine.Program) (b : Bool) (n : Nat) : PMF (Option Bool) :=
  (Native.ciphertext ((Native.generator length).message (F n) b)).bind fun
    | none => PMF.pure none
    | some bytes => Machine.Masking.output (.native code)
        (Machine.Masking.initial (.native code) ((Native.generator length).header n (F n))
          (F n).1.toList (F n).2.toList bytes) (time n)

theorem encryption_halts (b : Bool) (n : Nat) :
    Machine.HaltsWithin Native.freshEncryptionCode
      ((Native.generator length).message (F n) b).toList (8 * length n + 2) := by
  simpa [Native.generator, Native.freshEncryptionCode] using
    Machine.OneTimePad.fresh_halts ((Native.generator length).message (F n) b).toList

noncomputable def realization :
    (experiment length time F).Realization (observation length F) where
  actual := fun code _ => actual length time F code
  realizes p b n := by
    erw [actual, Native.ciphertext_eq_registered length n, PMF.bind_map]
    change _ = (((Native.generator length).ciphertext n
      ((Native.generator length).message (F n) b)).bind (p.1 n)).map some
    erw [PMF.map_bind]
    congr 1
    funext challenge
    exact p.2.realizes n challenge

def rules : Rules system (fun _ : Unit => Kind.native) :=
  Rules.fact system (fun _ : Unit => Kind.native) ()

def closed : rules.Proof (Foundation.Logic.Context.empty rules.syntaxOf) () :=
  rules.close () rfl

noncomputable def interpretation : Semantics rules (fun _ => experiment length time F) where
  branch _ i := Fin.elim0 i
  terminal _ _ := observation length F
  positive _ h := (Nat.lt_irrefl 0 h).elim

noncomputable def realized : (interpretation length time F).Realized :=
  fun _ _ => realization length time F

theorem run (code : Machine.Program) : Rules.run closed code = [] := by
  erw [Rules.run, closed, Rules.emit_close]
  rfl

theorem loss :
    (interpretation length time F).loss closed Fin.elim0 = fun _ => 0 :=
  (interpretation length time F).loss_close () rfl _

theorem secure :
    SecureOnWithin (Native.generator length).encryptionGoal
      ((Native.generator length).nativeClass time) F :=
  (interpretation length time F).sound closed (fun i => Fin.elim0 i)

/-- The original observer halts and realizes its specification on every
challenge. Both branches of the actual composed experiment have equal laws. -/
theorem execution (p : (experiment length time F).Packet) :
    (interpretation length time F).outputs closed p = [] ∧
    (interpretation length time F).endpoints closed p = [⟨(), rfl, p⟩] ∧
    (experiment length time F).object.execution.ExecutesWithin F p.2.code p.2.resources ∧
    (experiment length time F).object.execution.Realizes F p.1 p.2.code p.2.resources ∧
    ∀ n, actual length time F p.2.code false n = actual length time F p.2.code true n := by
  have h := (interpretation length time F).execution_of_empty (realized length time F)
    closed p (run p.2.code)
  exact ⟨(interpretation length time F).outputs_close () rfl p,
    (interpretation length time F).endpoints_close () rfl p,
    h.1, h.2.1, (realization length time F).equal p⟩

end Foundation.Symmetric.OneTimePad.Terminal
