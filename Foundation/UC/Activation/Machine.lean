module

public import Foundation.UC.Interaction

/-!
# An activation machine for typed request/reply systems

A controller has a private configuration, an instruction decoder and a well-founded
transition relation. One activation returns a value, samples locally or writes to a
specified port and suspends until the matching response. Configurations are abstract
and need not be finitely representable.
-/

@[expose] public section

namespace UC.Activation

/-- The effect at the active configuration and its possible successors. -/
inductive Instruction (I : Port) (X : Type) (Next : Type 1) where
  /-- Write the final output. -/
  | halt (x : X)
  /-- Make a local random transition. -/
  | random {Y : Type} (μ : PMF Y) (go : Y → Next)
  /-- Send a request and suspend until a reply arrives. -/
  | send (q : I.Request) (resume : I.Reply q → Next)

/-- A terminating activation controller. Successors are strictly smaller in the given order. -/
structure Machine (I : Port) (X : Type) where
  /-- Configurations including suspended continuations. -/
  Config : Type 1
  /-- Entry configuration. -/
  start : Config
  /-- Permitted control transfers. -/
  before : Config → Config → Prop
  /-- Every run terminates, including every branch of private randomness. -/
  terminates : WellFounded before
  /-- The decoder describes one transition without consulting protocol state. -/
  step : ∀ c, Instruction I X {d // before d c}

variable {I : Port} {X S : Type}

namespace Machine

variable (M : Machine I X)

/-- Compile control flow into a typed script from any configuration. -/
noncomputable def unfoldAt : M.Config → Script I X :=
  M.terminates.fix fun c rec =>
    match M.step c with
    | .halt x => .done x
    | .random μ go => .draw μ fun r => rec (go r).1 (go r).2
    | .send q k => .ask q fun r => rec (k r).1 (k r).2

/-- Execute directly from a configuration. The current backend state is passed only
to the transition kernel of the addressed port. -/
noncomputable def drive (h : Handler I S) : M.Config → S → PMF (X × S) :=
  M.terminates.fix fun c rec s =>
    match M.step c with
    | .halt x => PMF.pure (x, s)
    | .random μ go => μ.bind fun r => rec (go r).1 (go r).2 s
    | .send q k => (h q s).bind fun r => rec (k r.1).1 (k r.1).2 r.2

/-- The script implementing the initial configuration. -/
noncomputable def script := M.unfoldAt M.start

theorem drive_eq (h : Handler I S) (c : M.Config) (s : S) :
    M.drive h c s = (M.unfoldAt c).run h s := by
  induction c using M.terminates.induction generalizing s with
  | h c ih =>
    unfold drive unfoldAt
    rw [WellFounded.fix_eq, WellFounded.fix_eq M.terminates (C := fun _ => Script I X)]
    cases M.step c with
    | halt => rfl
    | random μ go => exact congrArg (PMF.bind μ) (funext fun r => ih _ (go r).2 s)
    | send q k => exact congrArg (PMF.bind (h q s)) (funext fun r => ih _ (k r.1).2 r.2)

/-- The possible immediate control transfers of a script. -/
inductive Child : Script I X → Script I X → Prop where
  /-- Transfer control after a response. -/
  | reply (q : I.Request) (k : I.Reply q → Script I X) (x : I.Reply q) :
      Child (k x) (.ask q k)
  /-- Transfer control after a local sample. -/
  | draw {Y : Type} (μ : PMF Y) (k : Y → Script I X) (x : Y) : Child (k x) (.draw μ k)

theorem wf : WellFounded (Child (I := I) (X := X)) := by
  constructor
  intro p
  induction p with
  | done => exact .intro _ fun _ e => nomatch e
  | ask q k ih =>
    constructor
    intro y h
    cases h with
    | reply _ _ x => exact ih x
  | draw μ k ih =>
    constructor
    intro y h
    cases h with
    | draw _ _ x => exact ih x

/-- Represent a script using its residual scripts as configurations. -/
def ofScript (p : Script I X) : Machine I X where
  Config := Script I X
  start := p
  before := Child
  terminates := wf
  step
    | .done x => .halt x
    | .ask q k => .send q fun r => ⟨k r, .reply q k r⟩
    | .draw μ k => .random μ fun r => ⟨k r, .draw μ k r⟩

theorem unfold_ofScript (p q : Script I X) : (ofScript p).unfoldAt q = q := by
  induction q with
  | done =>
    unfold unfoldAt
    erw [WellFounded.fix_eq]
    rfl
  | ask q k ih =>
    unfold unfoldAt
    erw [WellFounded.fix_eq]
    exact congrArg (Script.ask q) (funext ih)
  | draw μ k ih =>
    unfold unfoldAt
    erw [WellFounded.fix_eq]
    exact congrArg (Script.draw μ) (funext ih)

@[simp] theorem script_ofScript (p : Script I X) : (ofScript p).script = p :=
  unfold_ofScript p p

end Machine
end UC.Activation
