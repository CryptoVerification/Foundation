module

public import Foundation.UC.PPT.Bounds
public import Foundation.UC.PPT.Execution

/-!
# UC with concrete uniform cell programs

The admissible programs are finite networks, with one fixed piece of code at each leaf.
The policy supplies the closure witnesses for the generic restricted UC theorems.
-/

@[expose] public section

namespace UC.PPT

variable {H K A B C D : Nat → Port} {R : Family H A} {F : Family H B}
    {U : Family K C} {V : Family K D}

/-- An admissible simulator must be fixed independently of the environment program. -/
theorem Secure.dummy : Secure R F ↔ ∃ s : Agents B A, Agent s ∧
    Indist policy R (fun n => (F n).plug (s n)) :=
  RealizesIn.dummy

theorem Secure.par (h : Secure R F) (g : Secure U V) (hu : Local U) (hf : Local F) :
    Secure (fun n => (R n).par (U n)) (fun n => (F n).par (V n)) :=
  RealizesIn.par h g hu hf

theorem Secure.wrap (h : Secure R F) {p : Agents H K} (hp : Agent p) :
    Secure (fun n => (R n).wrap (p n)) (fun n => (F n).wrap (p n)) :=
  RealizesIn.wrap h hp

theorem Secure.trans {G : Family H C} (h : Secure R F) (g : Secure F G) :
    Secure R G := RealizesIn.trans h g

/-- The selected simulator is a finite network and its whole ideal experiment is bounded. -/
theorem Secure.simulator (h : Secure R F) (hf : Local F) {a : Agents A C} (ha : Agent a) :
    ∃ s : Agents B C, Agent s ∧
      Indist policy (fun n => (R n).plug (a n)) (fun n => (F n).plug (s n)) ∧
      ∀ Z : Tests H C, Test Z → ∃ t, PolynomiallyBounded t ∧
        ∀ n, Samples (((F n).plug (s n)).exec (Z n)) (t n) := by
  obtain ⟨s, hs, hi⟩ := h a ha
  exact ⟨s, hs, hi, fun _ hz => experiment hf hs hz⟩

end UC.PPT
