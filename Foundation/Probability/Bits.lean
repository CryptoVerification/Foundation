module

public import Foundation.Bits
public import Foundation.Probability.Events

/-!
# Probability on fixed-width bitstrings

Uniform bitstrings, invariance under XOR and independent bit sampling.
-/

public section

namespace Foundation.Bits
open Foundation.Probability

/-- Exact equality of distributions, including length zero. -/
theorem uniform_xor {length : Nat} (message : Bits length) :
    (uniform (Bits length)).map (xor message) = uniform (Bits length) :=
  uniform_map_equiv (xorEquiv message)

/-- Uniformity with the key in the first argument, as consumed by the machine. -/
theorem uniform_xor_right {length : Nat} (message : Bits length) :
    (uniform (Bits length)).map (fun key => xor key message) = uniform (Bits length) := by
  rw [show (fun key => xor key message) = xor message from funext (fun key => xor_comm key message)]
  exact uniform_xor message

/-- A uniform string is a uniform prefix with an independent final bit. -/
theorem uniform_snoc (width : Nat) :
    uniform (Bits (width + 1)) = sampleBit.bind
      (fun bit => (uniform (Bits width)).map (fun headBits => Fin.snoc headBits bit)) := by
  have h := uniform_map_equiv (Fin.snocEquiv (fun _ : Fin (width + 1) => Bool))
  rw [← uniform_pair, PMF.map_bind] at h
  simp only [PMF.map_comp, Function.comp_def] at h
  exact h.symm

theorem uniform_last (width : Nat) :
    (uniform (Bits (width + 1))).map (fun bits => bits (Fin.last width)) = sampleBit := by
  rw [uniform_snoc, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Fin.snoc_last]
  change sampleBit.bind
    (fun bit => (uniform (Bits width)).map (Function.const (Bits width) bit)) = sampleBit
  simp only [PMF.map_const, PMF.bind_pure]

end Foundation.Bits
