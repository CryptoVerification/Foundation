module

public import Foundation.Crypto.Semantics.Asymptotic.Negligible
public import Foundation.UC.Security

/-!
# Many sessions and statistical security

The protocol and port types may vary with the security parameter. At each parameter the
same error bound covers all environments and adversaries, including their joint scheduling.
-/

@[expose] public section

namespace UC

open scoped ENNReal

/-- A closed port has no possible requests. -/
def Port.empty : Port := ⟨Empty, Empty.elim⟩

/-- A numerical session tag represented by iterated disjoint sums. -/
def Port.copies (I : Port) : Nat → Port
  | 0 => .empty
  | k + 1 => I ⊞ I.copies k

/-- The system with no active sessions. -/
noncomputable def World.empty : World .empty .empty :=
  ⟨Unit, PMF.pure (), fun q => Empty.elim q, fun q => Empty.elim q⟩

variable {H A B : Port}

/-- A fixed number of separately initialized copies with distinct addresses. -/
noncomputable def World.copies (R : World H A) :
    (k : Nat) → World (H.copies k) (A.copies k)
  | 0 => .empty
  | k + 1 => R.par (R.copies k)

theorem Realizes.copies {R : World H A} {F : World H B} {ε : ℝ≥0∞}
    (h : Realizes R F ε) (k : Nat) : Realizes (R.copies k) (F.copies k) (k * ε) := by
  induction k with
  | zero =>
    simpa only [Port.copies, World.copies, Nat.cast_zero, zero_mul] using Realizes.refl World.empty
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ ε]
    exact h.par ih

/-- Parameter-dependent interfaces, including protocols with growing message spaces. -/
abbrev Family (H A : Nat → Port) := ∀ n, World (H n) (A n)

/-- A uniform negligible statistical error. No efficiency restriction is placed on tests. -/
def Statistical {H A B : Nat → Port} (R : Family H A) (F : Family H B) : Prop :=
  ∃ ε, Negligible ε ∧ ∀ n, Realizes (R n) (F n) (ε n)

namespace Statistical

variable {H A B K C D : Nat → Port} {R : Family H A} {F : Family H B}
    {G : Family H C} {U : Family K C} {V : Family K D}

theorem refl (R : Family H A) : Statistical R R :=
  ⟨_, Negligible.zero, fun n => Realizes.refl (R n)⟩

theorem trans (h : Statistical R F) (g : Statistical F G) : Statistical R G := by
  obtain ⟨_, e, p⟩ := h
  obtain ⟨_, d, q⟩ := g
  exact ⟨_, e.add d, fun n => (p n).trans (q n)⟩

theorem par (h : Statistical R F) (g : Statistical U V) :
    Statistical (fun n => (R n).par (U n)) (fun n => (F n).par (V n)) := by
  obtain ⟨_, e, p⟩ := h
  obtain ⟨_, d, q⟩ := g
  exact ⟨_, e.add d, fun n => (p n).par (q n)⟩

theorem wrap (h : Statistical R F) (p : ∀ n, Converter (H n) (K n)) :
    Statistical (fun n => (R n).wrap (p n)) (fun n => (F n).wrap (p n)) := by
  obtain ⟨_, e, h⟩ := h
  exact ⟨_, e, fun n => (h n).wrap (p n)⟩

/-- Any polynomial number of adaptively interleaved sessions has negligible total error. -/
theorem copies (h : Statistical R F) {p : Nat → Nat} (hp : PolynomiallyBounded p) :
    Statistical (fun n => (R n).copies (p n)) (fun n => (F n).copies (p n)) := by
  obtain ⟨_, e, h⟩ := h
  exact ⟨_, e.mul_polynomial hp, fun n => (h n).copies (p n)⟩

end Statistical
end UC
