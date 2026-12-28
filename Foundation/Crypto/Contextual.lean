module

public import Foundation.Crypto.Logic.General.FirstArrivalObservedBackend
public import Foundation.Crypto.Logic.Initialization.Interpretation
public import Foundation.Crypto.Logic.Polygraph.ExperimentSyntax
public import Foundation.Oracle.ContextualTransform
public import Foundation.Oracle.Query.Security

/-!
# Initial states and queries in adaptive game hops

Register an adaptive hop with separate initial-state and query obligations.
The model supplies the local simulation. The same observation law gives an
exact experiment generator, available under arbitrary common continuations.
-/

@[expose] public section

namespace Crypto.ContextualRule
open CryptoLogic

open Foundation.Logic Foundation.Probability CryptoOracle CryptoOracle.ContextualTransform
open scoped ENNReal
universe u v w

inductive Claim where
  | initial | allowed | observed
  deriving DecidableEq, Repr

abbrev presentation : Presentation where
  Judgment := Claim
  Rule := Unit
  arity := fun _ => 2
  premise := fun _ => Fin.cases .initial (fun _ => .allowed)
  conclusion := fun _ => .observed

abbrev context : Context presentation where
  length := 2
  claim := Fin.cases .initial (fun _ => .allowed)

def proof : Derivation presentation context .observed :=
  (Derivation.generator presentation ()).forest 0

section Adaptive
variable {Q A X Y B V : Type*} {left : Oracle Q A X} {right : Oracle Q A Y}
    {next : Nat → Option Nat} {S : X → Y → Prop}
    (C : Contract left right next S) (n : Nat) (μ : PMF X) (ν : PMF Y) (p : Program Q A B)
    (l : Outcome Q A B X → V) (r : Outcome Q A B Y → V)
    (view : ∀ x y, Related S x y → l x = r y)

noncomputable def model : Model presentation where
  Carrier := fun claim => match claim with
    | .initial => C.invariant n μ ν
    | .allowed => Allows next p n
    | .observed => ContextualEquivalence (runFrom left μ p) (runFrom right ν p) l r
  operation := fun _ children => C.observe (children 0) (children 1) l r view

include view in
theorem sound (initial : C.invariant n μ ν) (allowed : Allows next p n) :
    ContextualEquivalence (runFrom left μ p) (runFrom right ν p) l r :=
  proof.denote (Γ := context) (model C n μ ν p l r view)
    (fun i => by fin_cases i; exact initial; exact allowed)

include view in
/-- Every allowed test has zero gap. -/
theorem zero_gap (initial : C.invariant n μ ν) (allowed : Allows next p n)
    (test : V → Prop) :
    probabilityGap (eventProb ((runFrom left μ p).map l) test)
      (eventProb ((runFrom right ν p).map r) test) = 0 := by
  rw [ContextualEquivalence.iff_map.mp (sound C n μ ν p l r view initial allowed)]
  simp [probabilityGap]

end Adaptive

section Register
open Polygraph.Experiment

/-- Only the permitted view enters the exact generator. -/
noncomputable def generator {X Y : Type*} {V : Type u} {p : PMF X} {q : PMF Y}
    {l : X → V} {r : Y → V}
    (h : ContextualEquivalence p q l r) :
    ExactStep (.sample (p.map l)) (.sample (q.map r)) :=
  .distribution (ContextualEquivalence.iff_map.mp h)

noncomputable def under {X Y : Type*} {V B : Type u} {p : PMF X} {q : PMF Y} {l : X → V} {r : Y → V}
    (h : ContextualEquivalence p q l r) (k : V → Polygraph.Experiment.Program B) :
    ExactStep (.bind (.sample (p.map l)) k) (.bind (.sample (q.map r)) k) :=
  .bindFirst (generator h) k

end Register

section Initialized
open Initialization
variable {State Input Key Observed Other : Type*} {Output RightOutput : Type w}
    {step : State → PMF State} {rightStep : Other → PMF Other}
    (left : Experiment (Input := Input) (Key := Key) (Output := Output) (Observed := Observed) step)
    (right : Experiment (Input := Input) (Key := Key) (Output := RightOutput)
      (Observed := Observed) rightStep)
    (input : Input) (times : PMF Nat) (keysAt : Nat → PMF Key)

/-- A common key law conditional on initialization time and a certified
physical handoff allow replacement under a time-aware observer. -/
theorem initialized
    (hInit : (Initialization.model left right input times keysAt).Carrier .generated)
    (hNext : (Initialization.model left right input times keysAt).Carrier .continuation) :
    ContextualEquivalence (left.publicCost input) (right.publicCost input) id id ∧
      left.procedure.budget input = left.init.budget input + left.cap input ∧
      right.procedure.budget input = right.init.budget input + right.cap input := by
  have h := Initialization.sound left right input times keysAt hInit hNext
  exact ⟨ContextualEquivalence.iff_map.mpr (by simp only [PMF.map_id, h.1]), h.2⟩

end Initialized

section FirstArrival
open General General.FirstArrivalObservedBackend TimedExecution

/-- Replace the joint law of the physical terminal state and first arrival
time. Larger analysis horizons do not change either observation. -/
theorem firstArrival {K : CodeSystem} {m : K.Machine} {P : CryptoGoal.{u}} {V : Type*}
    (R : Runtime.{v, w} K m) (r : Profile P R) (F : InstanceFamily P) (code : K.Code m)
    (exec : r.ExecutesWithin R F code) (n : Nat)
    (l t : R.State × Nat → V)
    (joint : ContextualEquivalence (r.jointLaw code n (F n) false)
      (r.jointLaw code n (F n) true) l t)
    (a b : Nat) (ha : r.horizon n ≤ a) (hb : r.horizon n ≤ b) :
    ContextualEquivalence
      (runToBoundary (R.step code (r.context n (F n) false))
        (R.terminal code (r.context n (F n) false)) a (R.initial code (r.context n (F n) false)))
      (runToBoundary (R.step code (r.context n (F n) true))
        (R.terminal code (r.context n (F n) true)) b (R.initial code
            (r.context n (F n) true))) l t := by
  rw [r.jointLaw_of_le R F code exec n false a ha, r.jointLaw_of_le R F code exec n true b hb]
  exact joint

end FirstArrival
end Crypto.ContextualRule
