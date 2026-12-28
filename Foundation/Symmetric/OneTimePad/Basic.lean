module

public import Foundation.Probability.Bits
public import Foundation.Probability.Secrecy

/-!
# Perfect secrecy of the one-time pad

Information-theoretic secrecy of a single use with a fresh uniform key.
-/

@[expose] public section

namespace Foundation.Symmetric
open Foundation.Probability

namespace OneTimePad

def encrypt {length : Nat} (key message : Bits length) : Bits length := Bits.xor key message

def decrypt {length : Nat} (key ciphertext : Bits length) : Bits length := Bits.xor key ciphertext

@[simp] theorem correctness {length : Nat} (key message : Bits length) :
    decrypt key (encrypt key message) = message := Bits.xor_self_cancel key message

noncomputable def ciphertext {length : Nat} (message : Bits length) : ProbComp (Bits length) :=
  (uniform (Bits length)).map (fun key => encrypt key message)

theorem ciphertext_uniform {length : Nat} (message : Bits length) :
    ciphertext message = uniform (Bits length) :=
  Bits.uniform_xor_right message

/-- This channel factors through the terminal object: its output is a
single fixed state for each length, including length zero. -/
theorem independent (length : Nat) :
    InputIndependent (X := Stoch.of (Bits length)) (Y := Stoch.of (Bits length)) ciphertext :=
  (InputIndependent.stoch_iff _).mpr ⟨uniform (Bits length), ciphertext_uniform⟩

/-- Perfect secrecy against every probabilistic observer; there is no
computational restriction or approximation in this statement. -/
theorem perfect_secrecy {length : Nat} (left right : Bits length)
    (observer : Bits length → ProbComp Bool) :
    (ciphertext left).bind observer = (ciphertext right).bind observer :=
  ((independent length).post (Z := Stoch.of Bool) observer).equal_laws left right

end OneTimePad
end Foundation.Symmetric
