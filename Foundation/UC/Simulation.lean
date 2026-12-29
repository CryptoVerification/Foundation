module

public import Foundation.UC.Security

/-!
# Local stochastic simulations

A kernel may fill in hidden randomness that one world delays sampling until a later
activation. Commutation must hold jointly for the visible reply and the next hidden state.
-/

@[expose] public section

namespace UC

open Foundation.Probability

variable {H A B : Port} {S T : Type}

/-- One commuting square for each request, preserving correlations with the response. -/
def Commutes (f : Kernel S T) (h : Handler A S) (k : Handler A T) : Prop :=
  ∀ q s, ((h q s).bind fun r => (f r.2).map (r.1, ·)) = (f s).bind (k q)

theorem World.exec_kernel {W V : World H A} (f : Kernel W.State V.State)
    (init : W.init.bind f = V.init) (honest : Commutes f W.honest V.honest)
    (adv : Commutes f W.adversary V.adversary) (Z : Environment H A) :
    W.exec Z = V.exec Z := by
  have step : Commutes f W.handler V.handler := by
    rintro (q | q) s
    · exact honest q s
    · exact adv q s
  unfold exec
  rw [← init, PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext s
  induction Z generalizing s with
  | done => simp only [Script.run, PMF.pure_map, PMF.bind_const]
  | draw μ _ ih =>
    simp only [Script.run, PMF.map_bind, ih]
    exact PMF.bind_comm _ _ _
  | ask q k ih =>
    simp only [Script.run, PMF.map_bind]
    rw [← PMF.bind_bind, ← step, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, ih]

/-- Discharge all environment and adversary obligations by simulating the hidden state. -/
theorem Simulates.of_kernel {R : World H A} {F : World H B} {s : Converter B A}
    (f : Kernel (F.plug s).State R.State)
    (init : (F.plug s).init.bind f = R.init)
    (honest : Commutes f (F.plug s).honest R.honest)
    (adv : Commutes f (F.plug s).adversary R.adversary) : Simulates R F s 0 := by
  intro Z
  unfold World.accept
  rw [World.exec_kernel (W := F.plug s) (V := R) f init honest adv]
  simp

end UC
