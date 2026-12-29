module

public import Foundation.UC.Activation
public import Foundation.UC.PPT
public import Foundation.UC.Shared

/-!
# Joint-state security with uniform simulators

Each session supplies a local certificate. Only the simulator networks, not the
mathematical state abstractions, need uniform finite code. The store is initialized
once and may have a different type at each security parameter.
-/

@[expose] public section

namespace UC

variable {G : Nat → Type} {H K A B C D : Nat → Port}
    {R : ∀ n, Shared (G n) (H n) (A n)} {F : ∀ n, Shared (G n) (H n) (B n)}
    {U : ∀ n, Shared (G n) (K n) (C n)} {V : ∀ n, Shared (G n) (K n) (D n)}
    {a : Agents B A} {b : Agents D C}

/-- Combine uniform simulators even when both sessions change the same global state. -/
theorem PPT.Secure.joint (ha : PPT.Agent a) (hb : PPT.Agent b)
    (hr : ∀ n, (R n).Implements (F n) (a n)) (hu : ∀ n, (U n).Implements (V n) (b n))
    (μ : ∀ n, PMF (G n)) :
    PPT.Secure (fun n => ((R n).link (U n)).close (μ n))
      (fun n => ((F n).link (V n)).close (μ n)) :=
  RealizesIn.of_simulates (P := PPT.policy) (ha.par hb) Negligible.zero
    (fun n => ((hr n).link (hu n)).simulates (μ n))

/-- Translate the joint theorem to direct machine execution with the same policy. -/
theorem Activation.joint (ha : PPT.Agent a) (hb : PPT.Agent b)
    (hr : ∀ n, (R n).Implements (F n) (a n)) (hu : ∀ n, (U n).Implements (V n) (b n))
    (μ : ∀ n, PMF (G n)) :
    EmulatesIn PPT.policy (fun n => ((R n).link (U n)).close (μ n))
      (fun n => ((F n).link (V n)).close (μ n)) :=
  emulatesIn_iff.mpr (PPT.Secure.joint ha hb hr hu μ)

end UC
