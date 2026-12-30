module

public import Foundation.UC.PPT.Machine

/-!
# Cell traces with stateful randomized answers

A physical call submits one cell and gets a cell back. The handler threads the private
memory of the responding machine, including mutations visible to later calls.
-/

@[expose] public section

namespace UC.PPT

open CHK.PPT Foundation.Probability

variable {S : Type}

/-- A physical network connection, preserving the reply and private state jointly. -/
abbrev Link (S : Type) := Cell → S → PMF (Cell × S)

/-- Run a trace directly on the cell interface, without constructing a UC script. -/
noncomputable def execute (h : Link S) : Trace → S → PMF (Cell × S)
  | .ret x, s => PMF.pure (x, s)
  | .step p, s => execute h p s
  | .flip k, s => sampleBit.bind fun b => execute h (k b) s
  | .ask q k, s => (h q s).bind fun r => execute h (k r.1) r.2

/-- Adapt a typed receiver to the physical message representation. -/
noncomputable def connect (i : Shape) (h : Handler i.port S) : Link S :=
  fun x s => (h (i.unpack x) s).map (Prod.map (i.reply _) id)

theorem execute_eq (i : Shape) (h : Handler i.port S) (p : Trace) (s : S) :
    execute (connect i h) p s = (script i p).run h s := by
  induction p generalizing s with
  | ret => rfl
  | step _ ih => simp only [execute, script, Script.run, PMF.pure_bind, ih]
  | flip _ ih => simp only [execute, script, Script.run, ih]
  | ask _ _ ih =>
    simp only [execute, script, Script.run, connect, PMF.bind_map, Function.comp_def, Prod.map,
      id, ih]

/-- The direct cell experiment has exactly the same output law as the typed UC test. -/
theorem test_eq (i j : Shape) (p : Code) (n : Nat) (W : World i.port j.port) :
    W.exec (test i j p n) =
      W.init.bind (fun s => (execute (connect (.sum i j) W.handler)
        (p.run n .nil) s).map (fun r => r.1.test)) := by
  unfold World.exec test
  apply congrArg (PMF.bind _)
  funext s
  erw [execute_eq, Script.run_bind, PMF.map_bind]
  simp only [Script.run, PMF.pure_map]
  rfl

/-- One activation of the raw adversary updates exactly the two typed state registers. -/
theorem agent_eq (i j : Shape) (p : Code) (n : Nat) (h : Handler i.port S)
    (q : j.port.Request) (s : S) (t : Cell) :
    install h (agent i j p n).act q (s, t) =
      (execute (connect i h) (p.run n (.pair (j.pack q) t)) s).map
        (fun r => (j.decode q r.1.fst, r.2, r.1.snd)) := by
  simp only [install, agent, execute_eq, Script.run_bind, Script.run, PMF.map_bind, PMF.pure_map]
  rfl

end UC.PPT
