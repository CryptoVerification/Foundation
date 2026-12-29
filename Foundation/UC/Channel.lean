module

public import Foundation.Probability.Bits
public import Foundation.UC.Family
public import Foundation.UC.Simulation

/-!
# A passive channel with one pending observation

Each delivery uses a fresh shared uniform pad. The adversary can read the most recent
ciphertext once. A subsequent delivery overwrites the pending observation. The ideal
network exposes only a pending flag. Pads are a setup assumption of this channel.
-/

@[expose] public section

namespace UC.Channel

open Foundation Foundation.Probability

/-- Send a message and receive the delivered plaintext in the same activation. -/
abbrev messages (n : Nat) : Port := ⟨Bits n, fun _ => Bits n⟩

/-- Consume the latest pending ciphertext, if any. -/
abbrev wire (n : Nat) : Port := ⟨Unit, fun _ => Option (Bits n)⟩

/-- Consume the pending flag without access to message contents. -/
abbrev notice : Port := ⟨Unit, fun _ => Bool⟩

/-- Reliable delivery with a fresh pad for each transmission. -/
noncomputable def real (n : Nat) : World (messages n) (wire n) where
  State := Option (Bits n)
  init := PMF.pure none
  honest m _ := (uniform (Bits n)).map fun k =>
    let c := Bits.xor k m
    (Bits.xor k c, some c)
  adversary _ pending := PMF.pure (pending, none)

/-- Reliable delivery leaking only whether a new message has arrived since the last poll. -/
noncomputable def ideal (n : Nat) : World (messages n) notice where
  State := Bool
  init := PMF.pure false
  honest m _ := PMF.pure (m, true)
  adversary _ pending := PMF.pure (pending, false)

/-- Generate a simulated ciphertext only when the ideal flag is set. -/
noncomputable def simulator (n : Nat) : Converter notice (wire n) where
  State := Unit
  init := PMF.pure ()
  act _ _ := .ask () fun b =>
    if b then .draw (uniform (Bits n)) (fun c => .done (some c, ()))
    else .done (none, ())

/-- Fill in the unread ciphertext at an ideal state. -/
noncomputable def fill (n : Nat) : Kernel (Bool × Unit) (Option (Bits n)) :=
  fun st => if st.1 then (uniform (Bits n)).map some else PMF.pure none

theorem simulation (n : Nat) : Simulates (real n) (ideal n) (simulator n) 0 := by
  apply Simulates.of_kernel (R := real n) (F := ideal n) (s := simulator n) (fill n)
  · simp only [World.plug, joint, ideal, simulator, real, PMF.pure_map, PMF.pure_bind, fill,
      Bool.false_eq_true, if_false]
  · intro m s
    have key := Bits.uniform_xor_right (show Bits n from m)
    simp only [World.plug, onLeft, ideal, simulator, real, PMF.pure_map, PMF.pure_bind,
      PMF.bind_const, Bits.xor_self_cancel]
    change ((uniform (Bits n)).map some).map (m, ·) =
      (uniform (Bits n)).map (fun k => (m, some (Bits.xor k m)))
    conv => lhs; rw [← key]
    simp only [PMF.map_comp, Function.comp_def]
  · rintro _ ⟨b, ⟨⟩⟩
    cases b <;>
      simp only [World.plug, install, ideal, simulator, real, fill, Script.run, PMF.pure_bind,
        PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def, Bool.false_eq_true,
        if_false, if_true, PMF.bind_bind]

theorem secure (n : Nat) : Realizes (real n) (ideal n) 0 :=
  (simulation n).realizes

theorem statistical : Statistical real ideal :=
  ⟨_, Negligible.zero, secure⟩

end UC.Channel
