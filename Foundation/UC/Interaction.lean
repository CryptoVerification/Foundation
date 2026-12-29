module

public import Foundation.Probability.Boolean

/-!
# Typed interactive ports

An activation takes one request and returns one response. A script can sample privately,
make any well-founded sequence of calls, and select its next port using previous replies.
-/

@[expose] public section

namespace UC

/-- The response type is determined by the request. -/
structure Port where
  /-- Messages accepted by this port. -/
  Request : Type
  /-- The type of the matching reply. -/
  Reply : Request → Type

/-- Tag each request by its destination while retaining its exact reply type. -/
def Port.sum (I J : Port) : Port :=
  ⟨I.Request ⊕ J.Request, Sum.elim I.Reply J.Reply⟩

/-- Disjointly tagged protocol ports. -/
scoped infixr:65 " ⊞ " => Port.sum

/-- The transition kernel of a port with private memory. -/
abbrev Handler (I : Port) (S : Type) := (q : I.Request) → S → PMF (I.Reply q × S)

/-- Programs have no access to the private memory behind their port. -/
inductive Script (I : Port) (X : Type) : Type 1 where
  /-- Terminate with an output. -/
  | done (x : X)
  /-- Continue with the typed response to this request. -/
  | ask (q : I.Request) (k : I.Reply q → Script I X)
  /-- Continue using independent local coins. -/
  | draw {Y : Type} (law : PMF Y) (k : Y → Script I X)

/-- Implement an external port using internal calls and persistent state. -/
abbrev Service (I J : Port) (T : Type) :=
  (q : J.Request) → T → Script I (J.Reply q × T)

variable {I J K : Port} {X Y S T : Type}

namespace Script

/-- Sequence scripts without revealing the state of the underlying port. -/
def bind (p : Script I X) (k : X → Script I Y) : Script I Y :=
  match p with
  | .done x => k x
  | .ask q f => .ask q fun x => (f x).bind k
  | .draw μ f => .draw μ fun x => (f x).bind k

instance : Monad (Script I) where
  pure := done
  bind := bind

/-- Run a script, retaining the backend state for the continuation. -/
noncomputable def run (p : Script I X) (h : Handler I S) (s : S) : PMF (X × S) :=
  match p with
  | .done x => PMF.pure (x, s)
  | .ask q f => (h q s).bind fun r => (f r.1).run h r.2
  | .draw μ f => μ.bind fun x => (f x).run h s

theorem run_bind (p : Script I X) (k : X → Script I Y) (h : Handler I S) (s : S) :
    (p.bind k).run h s = (p.run h s).bind fun x => (k x.1).run h x.2 := by
  induction p generalizing s with
  | done => simp [bind, run]
  | ask _ _ ih | draw _ _ ih => simp only [bind, run, ih, PMF.bind_bind]

/-- Interpret requests locally, threading the service memory between activations. -/
def inline (p : Script J X) (a : Service I J T) (t : T) : Script I (X × T) :=
  match p with
  | .done x => .done (x, t)
  | .ask q k => (a q t).bind fun r => (k r.1).inline a r.2
  | .draw μ k => .draw μ fun x => (k x).inline a t

/-- Lift a program to the left component of a larger interface. -/
def left (J : Port) (p : Script I X) : Script (I ⊞ J) X :=
  match p with
  | .done x => .done x
  | .ask q k => .ask (.inl q) fun r => (k r).left J
  | .draw μ k => .draw μ fun x => (k x).left J

/-- Lift a program to the right component of a larger interface. -/
def right (I : Port) (p : Script J X) : Script (I ⊞ J) X :=
  match p with
  | .done x => .done x
  | .ask q k => .ask (.inr q) fun r => (k r).right I
  | .draw μ k => .draw μ fun x => (k x).right I

end Script

/-- Two interfaces to the same private state. -/
def route (h : Handler I S) (k : Handler J S) : Handler (I ⊞ J) S
  | .inl q => h q
  | .inr q => k q

theorem Script.run_left (p : Script I X) (h : Handler I S) (k : Handler J S) (s : S) :
    (p.left J).run (route h k) s = p.run h s := by
  induction p generalizing s with
  | done => rfl
  | ask q _ ih => exact congrArg (PMF.bind (h q s)) (funext fun r => ih r.1 r.2)
  | draw _ _ ih => simp only [left, run, ih]

theorem Script.run_right (p : Script J X) (h : Handler I S) (k : Handler J S) (s : S) :
    (p.right I).run (route h k) s = p.run k s := by
  induction p generalizing s with
  | done => rfl
  | ask q _ ih => exact congrArg (PMF.bind (k q s)) (funext fun r => ih r.1 r.2)
  | draw _ _ ih => simp only [right, run, ih]

/-- Execute a service on a backend. Both memories survive the activation. -/
noncomputable def install (h : Handler I S) (a : Service I J T) : Handler J (S × T) :=
  fun q st => ((a q st.2).run h st.1).map fun r => (r.1.1, r.2, r.1.2)

theorem Script.run_inline (p : Script J X) (a : Service I J T) (h : Handler I S) (s : S) (t : T) :
    (p.inline a t).run h s = (p.run (install h a) (s, t)).map
      (fun r => ((r.1, r.2.2), r.2.1)) := by
  induction p generalizing s t with
  | done => simp only [inline, run, PMF.pure_map]
  | ask q f ih =>
    simp only [inline, run_bind, run, PMF.map_bind, install, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun r => ih r.1.1 r.2 r.1.2)
  | draw _ _ ih => simp only [inline, run, ih, PMF.map_bind]

end UC
