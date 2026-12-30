module

public import Foundation.UC.Shared.System

/-!
# Joint-state composition

Only private initialization uses independence. The store may be changed by either session
on either port. No condition relates the two sessions' update functions.
-/

@[expose] public section

namespace UC.Shared

variable {G : Type} {H K A B C D : Port}
    {R : Shared G H A} {F : Shared G H B} {U : Shared G K C} {V : Shared G K D}
    {a : Converter B A} {b : Converter D C}

/-- Combine local certificates into a certificate usable again in a larger network. -/
noncomputable def Implements.link (h : R.Implements F a) (k : U.Implements V b) :
    (R.link U).Implements (F.link V) (a.par b) where
  state st := (((h.state st.1).1, (k.state st.2).1), (h.state st.1).2, (k.state st.2).2)
  init := by
    let pack := fun (s : F.State × a.State) (t : V.State × b.State) =>
      ((s.1, t.1), s.2, t.2)
    have e : (joint R.init U.init).map (fun st => pack (h.state st.1) (k.state st.2)) =
        (R.init.map h.state).bind (fun s => (U.init.map k.state).map (pack s)) := by
      simp only [joint, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
    refine e.trans ?_
    rw [h.init, k.init]
    simp only [Shared.link, Converter.par, joint, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def, pack]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
  honest := by
    rintro (q | q) ⟨⟨s, t⟩, g⟩
    · have e := congrArg (PMF.map (fun r =>
        (r.1, (((r.2.1.1, (k.state t).1), r.2.1.2), r.2.2, (k.state t).2))))
        (h.honest q (s, g))
      simp only [onLeft, PMF.map_comp] at e
      simp only [Shared.link, route, first, onLeft]
      erw [PMF.map_comp, PMF.map_comp]
      exact e
    · have e := congrArg (PMF.map (fun r =>
        (r.1, ((((h.state s).1, r.2.1.1), r.2.1.2), (h.state s).2, r.2.2))))
        (k.honest q (t, g))
      simp only [onLeft, PMF.map_comp] at e
      simp only [Shared.link, route, second, onLeft]
      erw [PMF.map_comp, PMF.map_comp]
      exact e
  network := by
    rintro (q | q) ⟨⟨s, t⟩, g⟩
    · have e := congrArg (PMF.map (fun r =>
        (r.1, (((r.2.1.1, (k.state t).1), r.2.1.2), r.2.2, (k.state t).2))))
        (h.network q (s, g))
      simp only [install, PMF.map_comp] at e
      simp only [Shared.link, route, first, install, Converter.par, Script.run_bind,
        Script.run, lift]
      erw [PMF.map_comp, Script.run_left, run_first]
      simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
      exact e
    · have e := congrArg (PMF.map (fun r =>
        (r.1, ((((h.state s).1, r.2.1.1), r.2.1.2), (h.state s).2, r.2.2))))
        (k.network q (t, g))
      simp only [install, PMF.map_comp] at e
      simp only [Shared.link, route, second, install, Converter.par, Script.run_bind,
        Script.run, lift]
      erw [PMF.map_comp, Script.run_right, run_second]
      simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
      exact e

theorem Implements.compose (h : R.Implements F a) (k : U.Implements V b) (μ : PMF G) :
    Realizes ((R.link U).close μ) ((F.link V).close μ) 0 :=
  ((h.link k).simulates μ).realizes

end UC.Shared
