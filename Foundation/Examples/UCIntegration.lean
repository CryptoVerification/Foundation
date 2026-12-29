module

public import Foundation.UC

/-!
# End-to-end checks of machine and shared-state composition
-/

@[expose] public section

namespace UCIntegration

open UC Foundation.Probability

namespace Cells

open UC.PPT CHK.PPT

/-- A real device echoes client messages and always clears the network reply. -/
noncomputable def real := world .cell .cell .input (.pair .nil (.snd .input))

/-- The ideal device echoes on both ports. -/
noncomputable def ideal := world .cell .cell .input .input

/-- Hide the ideal network echo while leaving the client interface untouched. -/
noncomputable def mask := agent .cell .cell (.pair .nil .nil)

theorem simulation (n : Nat) : Simulates (real n) (ideal n) (mask n) 0 := by
  have e : ∀ Z, ((ideal n).plug (mask n)).exec Z = (real n).exec Z := by
    apply World.exec_eq (W := (ideal n).plug (mask n)) (V := real n) Prod.fst
    · simp only [real, ideal, mask, world, agent, World.plug, joint, PMF.pure_bind, PMF.pure_map]
    · intro q s
      simp only [real, ideal, mask, world, agent, World.plug, onLeft, localStep, Code.run,
        Trace.law, PMF.pure_map]
      rfl
    · intro q s
      simp only [real, ideal, mask, world, agent, World.plug, install, localStep, Code.run,
        Trace.bind, Trace.law, script, Script.bind, Script.run, PMF.pure_bind, PMF.pure_map]
      rfl
  exact (World.Near.refl _).congr fun Z => (e Z).symm

theorem secure : Secure real ideal :=
  RealizesIn.of_simulates (P := policy) (s := mask)
    (Agent.code .cell .cell (.pair .nil .nil)) Negligible.zero simulation

example : Secure (fun n => (real n).par (real n)) (fun n => (ideal n).par (ideal n)) :=
  secure.par secure (.code _ _ _ _) (.code _ _ _ _)

example : Activation.EmulatesIn policy real ideal := Activation.emulatesIn_iff.mpr secure

-- A counted loop uses the previous response as its next request.
example : ∃ t, PolynomiallyBounded t ∧ ∀ n,
    Samples (((real n).plug (mask n)).exec (test .cell .cell (.loop .ask) n)) (t n) :=
  experiment (.code _ _ _ _) (.code _ _ _) (.code _ _ _)

end Cells

namespace Register

/-- A read on the honest port, a write on the network port. -/
abbrev get : Port := ⟨Unit, fun _ => Bool⟩

/-- A write returns the previous value. -/
abbrev put : Port := ⟨Bool, fun _ => Bool⟩

/-- The private flag tracks whether the session was activated. -/
noncomputable def real : Shared Bool get put where
  State := Bool
  init := PMF.pure false
  honest _ st := PMF.pure (st.2, true, st.2)
  network b st := PMF.pure (st.2, true, b)

/-- Drop the unused private flag while retaining the shared register. -/
noncomputable def ideal : Shared Bool get put where
  State := Unit
  init := PMF.pure ()
  honest _ st := PMF.pure (st.2, (), st.2)
  network b st := PMF.pure (st.2, (), b)

/-- Both ports preserve the joint reply and register update at every store value. -/
noncomputable def certificate : real.Implements ideal (.copy put) where
  state _ := ((), ())
  init := by simp only [real, ideal, Converter.copy, joint, PMF.pure_map, PMF.pure_bind]
  honest := by
    intro q s
    simp only [real, ideal, onLeft, PMF.pure_map]
    rfl
  network := by
    intro q s
    simp only [real, ideal, install, Converter.copy, Script.run, PMF.pure_bind, PMF.pure_map]
    rfl

example (μ : PMF Bool) :
    Realizes ((real.link real).close μ) ((ideal.link ideal).close μ) 0 :=
  certificate.compose certificate μ

/-- Write through the first session and read through the second. -/
def observe : Environment (get ⊞ get) (put ⊞ put) :=
  .ask (.inr (.inl true)) fun _ => .ask (.inl (.inr ())) .done

theorem shared_read :
    ((real.link real).close (PMF.pure false)).exec observe = PMF.pure true := by
  simp only [World.exec, World.handler, Shared.close, Shared.link, real, joint, observe,
    route, Shared.first, Shared.second, Script.run, PMF.pure_map, PMF.pure_bind]
  erw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]

theorem private_read :
    ((real.close (PMF.pure false)).par (real.close (PMF.pure false))).exec observe =
      PMF.pure false := by
  simp only [World.exec, World.handler, World.par, Shared.close, real, joint, observe,
    route, onLeft, onRight, Script.run, PMF.pure_map, PMF.pure_bind]
  erw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]

/-- A cell program addressing both the network and honest sides of the two sessions. -/
def probe : CHK.PPT.Code :=
  let tag := CHK.PPT.Code.pair .nil .nil
  let write := CHK.PPT.Code.pair tag (.pair .nil tag)
  let readSecond := CHK.PPT.Code.pair .nil (.pair tag .nil)
  .seq (.seq write .ask) (.seq readSecond .ask)

example : PPT.Test (PPT.test (.sum .poll .poll) (.sum .bit .bit) probe) := .code _ _ _

theorem probe_reads_shared (n : Nat) :
    ((real.link real).close (PMF.pure false)).exec
      (PPT.test (.sum .poll .poll) (.sum .bit .bit) probe n) = PMF.pure true := by
  let h := PPT.Shape.sum .poll .poll
  let a := PPT.Shape.sum .bit .bit
  erw [PPT.test_eq h a probe n]
  have trace : probe.run n .nil =
      (Nat.repeat CHK.PPT.Trace.step 11 (.ask
        (.reply (.stop (.bit true))) fun _ =>
          Nat.repeat CHK.PPT.Trace.step 8 (.ask (.stop (.reply .nil)) .ret))) := by
    rfl
  rw [trace]
  simp only [Shared.close, Shared.link, real, joint, PMF.pure_bind, PMF.pure_map,
    Nat.repeat, PPT.execute]
  let link : PPT.Link ((Bool × Bool) × Bool) :=
    PPT.connect (h.sum a) ((real.link real).close (PMF.pure false)).handler
  have left : link (.reply (.stop (.bit true))) ((false, false), false) =
      PMF.pure (.nil, (true, false), true) := by
    change PMF.map (Prod.map CHK.PPT.Cell.bit id)
      ((PMF.pure (false, true, true)).map (fun r => (r.1, (r.2.1, false), r.2.2))) = _
    rw [PMF.pure_map, PMF.pure_map]
    rfl
  have right : link (.stop (.reply .nil)) ((true, false), true) =
      PMF.pure (.bit true, (true, true), true) := by
    change PMF.map (Prod.map CHK.PPT.Cell.bit id)
      ((PMF.pure (true, true, true)).map (fun r => (r.1, (true, r.2.1), r.2.2))) = _
    rw [PMF.pure_map, PMF.pure_map]
    rfl
  change PMF.map (fun r => r.1.test)
    ((link (.reply (.stop (.bit true))) ((false, false), false)).bind fun r =>
      (link (.stop (.reply .nil)) r.2).bind fun z => PMF.pure (z.1, z.2)) = _
  rw [left, PMF.pure_bind, right, PMF.pure_bind, PMF.pure_map]
  rfl

theorem joint_machine (μ : Nat → PMF Bool) :
    Activation.EmulatesIn PPT.policy
      (fun n => (real.link real).close (μ n)) (fun n => (ideal.link ideal).close (μ n)) :=
  Activation.joint (G := fun _ => Bool)
    (R := fun _ => real) (F := fun _ => ideal) (U := fun _ => real) (V := fun _ => ideal)
    (.copy (fun _ => put)) (.copy (fun _ => put)) (fun _ => certificate) (fun _ => certificate) μ

end Register
end UCIntegration
