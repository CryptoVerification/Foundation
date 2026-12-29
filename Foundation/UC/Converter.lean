module

public import Foundation.UC.World

/-!
# Stateful converters

The converter on the adversarial port cannot issue honest requests. Its entire private
memory is sampled independently of the world and persists between successive activations.
-/

@[expose] public section

namespace UC

open scoped ENNReal

/-- A private state machine that implements an outer port using an inner one. -/
structure Converter (A B : Port) where
  /-- Persistent private memory. -/
  State : Type
  /-- Distribution before the first request. -/
  init : PMF State
  /-- Adaptive calls made during each activation. -/
  act : Service A B State

variable {H K A B C : Port} {S T : Type}

namespace Converter

/-- Forward exactly one request, revealing no additional information. -/
noncomputable def copy (A : Port) : Converter A A where
  State := Unit
  init := PMF.pure ()
  act q _ := .ask q fun x => .done (x, ())

/-- Plug the first converter into the second while retaining both memories. -/
noncomputable def seq (a : Converter A B) (b : Converter B C) : Converter A C where
  State := a.State × b.State
  init := joint a.init b.init
  act q st := ((b.act q st.2).inline a.act st.1).bind fun r =>
    .done (r.1.1, r.2, r.1.2)

/-- An honest request bypasses the adversarial converter. -/
def service (H : Port) (a : Converter A B) : Service (H ⊞ A) (H ⊞ B) a.State
  | .inl q, t => .ask (.inl q) fun x => .done (x, t)
  | .inr q, t => (a.act q t).right H

end Converter

namespace World

/-- Attach an adversary or simulator to the network side of a world. -/
noncomputable def plug (W : World H A) (a : Converter A B) : World H B where
  State := W.State × a.State
  init := joint W.init a.init
  honest := onLeft W.honest
  adversary := install W.adversary a.act

theorem plug_eq (W : World H A) (a : Converter A B) :
    W.plug a = W.extend a.init (a.service H) := by
  have hh : onLeft (T := a.State) W.honest =
      (fun q => install W.handler (a.service H) (.inl q)) := by
    funext q st
    simp only [onLeft, install, Converter.service, Script.run, handler, route]
    erw [PMF.map_bind]
    simp only [PMF.pure_map]
    rfl
  have ha : install W.adversary a.act =
      (fun q => install W.handler (a.service H) (.inr q)) := by
    funext q st
    simp only [install, Converter.service, handler]
    erw [Script.run_right]
    rfl
  unfold plug extend
  rw [hh, ha]

variable {W V : World H A} {ε : ℝ≥0∞}

theorem Near.plug (p : W.Near V ε) (a : Converter A B) :
    (W.plug a).Near (V.plug a) ε := by
  rw [plug_eq, plug_eq]
  exact p.extend _ _

theorem exec_copy (W : World H A) (Z : Environment H A) :
    (W.plug (.copy A)).exec Z = W.exec Z := by
  apply exec_eq (W := W.plug (.copy A)) (V := W) (fun s => s.1)
  · simp only [plug, joint, Converter.copy, PMF.pure_map, PMF.map_bind]
    exact PMF.bind_pure _
  · intro q s
    simp only [plug, onLeft, PMF.map_comp, Function.comp_def, Prod.map, id]
    exact PMF.map_id _
  · intro q s
    simp only [plug, install, Converter.copy, Script.run, PMF.map_bind, PMF.pure_map]
    exact PMF.bind_pure _

theorem exec_seq (W : World H A) (a : Converter A B) (b : Converter B C)
    (Z : Environment H C) : ((W.plug a).plug b).exec Z = (W.plug (a.seq b)).exec Z := by
  apply exec_eq (W := (W.plug a).plug b) (V := W.plug (a.seq b))
    (fun s => (s.1.1, s.1.2, s.2))
  · simp only [plug, joint, Converter.seq, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
  · intro q s
    simp only [plug, onLeft, PMF.map_comp, Function.comp_def, Prod.map, id]
  · intro q s
    simp only [plug, install, Converter.seq, Script.run_bind, Script.run, Script.run_inline,
      PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def, Prod.map, id]
    rfl

end World
end UC
