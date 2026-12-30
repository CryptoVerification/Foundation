module

public import Foundation.UC.Security

/-!
# Joint state with one mutable store

A session owns a private register and has access to the same store as every other session.
Each transition commits its reply, new private register and new store jointly.
-/

@[expose] public section

namespace UC

/-- An open protocol that may read and update the ambient store on either interface. -/
structure Shared (G : Type) (H A : Port) where
  /-- Session-local memory. -/
  State : Type
  /-- Initialize only the local memory. -/
  init : PMF State
  /-- Honest activation. -/
  honest : Handler H (State × G)
  /-- Network activation. -/
  network : Handler A (State × G)

namespace Shared

variable {G S T X : Type} {H K A B : Port}

/-- Supply a single store for the entire system, regardless of the number of sessions. -/
noncomputable def close (R : Shared G H A) (μ : PMF G) : World H A :=
  ⟨R.State × G, joint R.init μ, R.honest, R.network⟩

/-- Run one session while preserving the other session's private register. -/
noncomputable def first (h : Handler H (S × G)) : Handler H ((S × T) × G) :=
  fun q st => (h q (st.1.1, st.2)).map fun r => (r.1, (r.2.1, st.1.2), r.2.2)

/-- Run the other session on the same mutable store. -/
noncomputable def second (h : Handler H (T × G)) : Handler H ((S × T) × G) :=
  fun q st => (h q (st.1.2, st.2)).map fun r => (r.1, (st.1.1, r.2.1), r.2.2)

/-- Combine sessions without copying the store. -/
noncomputable def link (R : Shared G H A) (U : Shared G K B) :
    Shared G (H ⊞ K) (A ⊞ B) where
  State := R.State × U.State
  init := joint R.init U.init
  honest := route (first R.honest) (second U.honest)
  network := route (first R.network) (second U.network)

theorem run_first (p : Script H X) (h : Handler H (S × G)) (s : S) (t : T) (g : G) :
    p.run (first h) ((s, t), g) =
      (p.run h (s, g)).map (fun r => (r.1, (r.2.1, t), r.2.2)) := by
  induction p generalizing s g with
  | done => simp only [Script.run, PMF.pure_map]
  | draw _ _ ih => simp only [Script.run, PMF.map_bind, ih]
  | ask _ _ ih =>
    simp only [Script.run, first, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]

theorem run_second (p : Script H X) (h : Handler H (T × G)) (s : S) (t : T) (g : G) :
    p.run (second h) ((s, t), g) =
      (p.run h (t, g)).map (fun r => (r.1, (s, r.2.1), r.2.2)) := by
  induction p generalizing t g with
  | done => simp only [Script.run, PMF.pure_map]
  | draw _ _ ih => simp only [Script.run, PMF.map_bind, ih]
  | ask _ _ ih =>
    simp only [Script.run, second, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]

/-- Extend a private representation to the store and a separate simulator register. -/
def lift (f : S → T × X) (s : S × G) := (((f s.1).1, s.2), (f s.1).2)

/-- Local simulation stable under arbitrary changes of the ambient store between calls.
The simulator has access to the ideal network port only. -/
structure Implements (R : Shared G H A) (F : Shared G H B) (a : Converter B A) where
  /-- Represent real local state by ideal local state and simulator memory. -/
  state : R.State → F.State × a.State
  /-- Start the ideal session and simulator independently. -/
  init : R.init.map state = joint F.init a.init
  /-- The joint honest reply, store and private memories commute with the representation. -/
  honest : ∀ q s, (R.honest q s).map (Prod.map id (lift state)) =
    onLeft F.honest q (lift state s)
  /-- The simulator reproduces the same joint transition for a network request. -/
  network : ∀ q s, (R.network q s).map (Prod.map id (lift state)) =
    install F.network a.act q (lift state s)

variable {R : Shared G H A} {F : Shared G H B} {a : Converter B A}

theorem Implements.simulates (h : R.Implements F a) (μ : PMF G) :
    Simulates (R.close μ) (F.close μ) a 0 := by
  apply (World.Near.refl _).congr
  apply World.exec_eq (W := R.close μ) (V := (F.close μ).plug a) (lift h.state) _ h.honest h.network
  change (joint R.init μ).map (lift h.state) = joint (joint F.init μ) a.init
  have e : (joint R.init μ).map (lift h.state) =
      (R.init.map h.state).bind (fun z => μ.map fun g => ((z.1, g), z.2)) := by
    simp only [joint, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, lift]
  rw [e, h.init]
  simp only [joint, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

end Shared
end UC
