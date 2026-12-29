module

public import Foundation.UC.Converter

/-!
# Adaptive interleaving of private sessions

Each session retains its own state. Both ports have session tags. A single environment may
correlate all requests and choose their order after observing earlier replies.
-/

@[expose] public section

namespace UC

open scoped ENNReal

variable {H K A B C D : Port} {S T X : Type}

namespace World

/-- Independent memories with a common scheduler. -/
noncomputable def par (W : World H A) (V : World K B) : World (H ⊞ K) (A ⊞ B) where
  State := W.State × V.State
  init := joint W.init V.init
  honest := route (onLeft W.honest) (onRight V.honest)
  adversary := route (onLeft W.adversary) (onRight V.adversary)

/-- Run the right session inside a test of the left session. -/
def frameR (H A : Port) (V : World K B) :
    Service (H ⊞ A) ((H ⊞ K) ⊞ (A ⊞ B)) V.State
  | .inl (.inl q), t => .ask (.inl q) fun x => .done (x, t)
  | .inl (.inr q), t => .draw (V.honest q t) .done
  | .inr (.inl q), t => .ask (.inr q) fun x => .done (x, t)
  | .inr (.inr q), t => .draw (V.adversary q t) .done

/-- Run the left session inside a test of the right session. -/
def frameL (K B : Port) (W : World H A) :
    Service (K ⊞ B) ((H ⊞ K) ⊞ (A ⊞ B)) W.State
  | .inl (.inl q), t => .draw (W.honest q t) .done
  | .inl (.inr q), t => .ask (.inl q) fun x => .done (x, t)
  | .inr (.inl q), t => .draw (W.adversary q t) .done
  | .inr (.inr q), t => .ask (.inr q) fun x => .done (x, t)

theorem exec_par_right (W : World H A) (V : World K B) (Z : Environment (H ⊞ K) (A ⊞ B)) :
    (W.par V).exec Z = W.exec (pull V.init (frameR H A V) Z) := by
  rw [← exec_extend]
  apply exec_eq (W := W.par V) (V := W.extend V.init (frameR H A V)) id
  · exact PMF.map_id _
  all_goals
    rintro (q | q) s <;>
      simp only [par, extend, route, onLeft, onRight,
        id, install, frameR, Script.run, handler] <;>
      erw [PMF.map_comp, PMF.map_bind] <;> apply congrArg (PMF.bind _) <;>
      funext r <;> erw [PMF.pure_map] <;> rfl

theorem exec_par_left (W : World H A) (V : World K B) (Z : Environment (H ⊞ K) (A ⊞ B)) :
    (W.par V).exec Z = V.exec (pull W.init (frameL K B W) Z) := by
  rw [← exec_extend]
  apply exec_eq (W := W.par V) (V := V.extend W.init (frameL K B W)) Prod.swap
  · simp only [par, extend, joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm W.init V.init (fun s t => PMF.pure (t, s))
  all_goals
    rintro (q | q) s <;>
      simp only [par, extend, route, onLeft, onRight,
        install, frameL, Script.run, handler] <;>
      erw [PMF.map_comp, PMF.map_bind] <;> apply congrArg (PMF.bind _) <;>
      funext r <;> erw [PMF.pure_map] <;> rfl

theorem Near.par {W W' : World H A} {V V' : World K B} {ε δ : ℝ≥0∞}
    (p : W.Near W' ε) (q : V.Near V' δ) :
    (W.par V).Near (W'.par V') (ε + δ) := by
  apply Near.trans (V := W'.par V)
  · intro Z
    unfold accept
    rw [exec_par_right, exec_par_right]
    exact p _
  · intro Z
    unfold accept
    rw [exec_par_left, exec_par_left]
    exact q _

end World

/-- Run independent converters, dispatching each request by session tag. -/
noncomputable def Converter.par (a : Converter A C) (b : Converter B D) :
    Converter (A ⊞ B) (C ⊞ D) where
  State := a.State × b.State
  init := joint a.init b.init
  act
    | .inl q, s => ((a.act q s.1).left B).bind fun r => .done (r.1, r.2, s.2)
    | .inr q, s => ((b.act q s.2).right A).bind fun r => .done (r.1, s.1, r.2)

theorem Script.run_onLeft (p : Script A X) (h : Handler A S) (s : S) (t : T) :
    p.run (onLeft h) (s, t) = (p.run h s).map (fun r => (r.1, r.2, t)) := by
  induction p generalizing s with
  | done => simp only [run, PMF.pure_map]
  | draw _ _ ih => simp only [run, PMF.map_bind, ih]
  | ask _ _ ih => simp only [run, onLeft, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]

theorem Script.run_onRight (p : Script B X) (h : Handler B T) (s : S) (t : T) :
    p.run (onRight h) (s, t) = (p.run h t).map (fun r => (r.1, s, r.2)) := by
  induction p generalizing t with
  | done => simp only [run, PMF.pure_map]
  | draw _ _ ih => simp only [run, PMF.map_bind, ih]
  | ask _ _ ih => simp only [run, onRight, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]

/-- Interchange for simulators. The proof permutes the four private state components. -/
theorem World.exec_par_plug (W : World H A) (V : World K B)
    (a : Converter A C) (b : Converter B D) (Z : Environment (H ⊞ K) (C ⊞ D)) :
    ((W.plug a).par (V.plug b)).exec Z = ((W.par V).plug (a.par b)).exec Z := by
  apply exec_eq (W := (W.plug a).par (V.plug b)) (V := (W.par V).plug (a.par b))
    (fun s => ((s.1.1, s.2.1), s.1.2, s.2.2))
  · simp only [par, plug, Converter.par, joint, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
  · rintro (q | q) s <;>
      simp only [par, plug, route, onLeft, onRight, PMF.map_comp, Function.comp_def] <;>
      erw [PMF.map_comp, PMF.map_comp] <;> rfl
  · rintro (q | q) ⟨⟨s, u⟩, t, v⟩ <;>
      simp only [par, plug, route, onLeft, onRight, install, Converter.par, Script.run_bind,
        Script.run, PMF.map_comp, Function.comp_def]
    · erw [Script.run_left, Script.run_onLeft]
      simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
      erw [PMF.map_comp]
      rfl
    · erw [Script.run_right, Script.run_onRight]
      simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
      erw [PMF.map_comp]
      rfl

end UC
