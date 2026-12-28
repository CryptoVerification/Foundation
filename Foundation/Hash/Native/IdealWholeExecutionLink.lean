module

public import Foundation.Hash.Native.IdealWholeExecutionService

/-!
# Realizing the typed ideal experiment

End-to-end realization of the typed ideal world for every implementing
caller. The concrete image is a suffix of the original caller determined
by its code alone. It invokes the same fixed two-window service at every
public width. Both the external history and the actual returned buffers are
available before the projection to the ordinary ideal-world transcript.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Dual

local notation "Private" => Table n κ × State
local notation "Message" => List (Bits κ)
local notation "Public" => Request n κ
local notation "Answer" => Bits n
variable {A : Type}


abbrev Observed (n κ : Nat) (State : Type) :=
  List Bool × (Table n κ × State) × History

def visible (o : ServiceCompiler.Observation Private Message Answer) : Observed n κ State :=
  (o.answer, o.state, o.rounds.map Prod.fst)

def typed (encode : A → List Bool) (o : Outcome Public Answer A Private) : Observed n κ State :=
  (encode o.result, o.state, o.trace.map fun entry => (packet entry.1, entry.2.toList))

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)

/-- Only the simulation vector accepts a compression packet. -/
noncomputable def ports : ServiceCompiler.Vector → ServiceCompiler.Handler Private Message Answer
  | .simulate => handler initial terminal ideal
  | .forward => fun s raw => match raw with
    | false :: _ => handler initial terminal ideal s raw
    | _ => PMF.pure ⟨s, [], [], 0, retained s⟩

noncomputable def linked (code : Code) (input : List Bool) (fuel : Nat) (s : Private) :=
  ServiceCompiler.run (ServiceCompiler.link .simulate code) retained (ports initial terminal ideal)
    fuel input s

def prepend (raw answer : List Bool) (out : Observed n κ State) : Observed n κ State :=
  (out.1, out.2.1, (raw, answer) :: out.2.2)

theorem reference_visible (encode : A → List Bool) (p : Program Public Answer A) (s : Private) :
    (ServiceCompiler.reference (codec n κ encode)
      (interface initial terminal ideal) p s).map visible =
      (p.run (idealWorld ideal initial terminal) s).map (typed encode) := by
  induction p generalizing s with
  | done a => rw [ServiceCompiler.reference, Program.run, PMF.pure_map, PMF.pure_map]; rfl
  | coin k ih =>
      rw [ServiceCompiler.reference, Program.run, PMF.map_bind, PMF.map_bind]
      exact congrArg (PMF.bind sampleBit) (funext fun b => ih b s)
  | query q next ih =>
      obtain ⟨table, state⟩ := s
      rw [ServiceCompiler.reference, Program.run, interface, ← worldLaw_projection,
        PMF.map_bind, PMF.map_bind, PMF.bind_map, PMF.bind_map]
      congr 1
      funext reply
      have h := congrArg (PMF.map (prepend (n := n) (κ := κ) (State := State)
        (packet q) reply.value.toList)) (ih reply.value (reply.table, reply.state))
      simp only [PMF.map_comp] at h ⊢
      exact h

variable {code : Code} {fuel room : Nat} {input : List Bool}
    {encode : A → List Bool} {p : CryptoOracle.Program (Request n κ) (Bits n) A}

/-- The full answer, saved state, and paired upper and lower transcripts.
The simulation vector is selected by the generated image. -/
theorem linked_joint
    (impl : ServiceCompiler.Implements (codec n κ encode) code room fuel (.initial () input) p)
    (s : Private) :
    (linked initial terminal ideal code input fuel s).map ServiceCompiler.read =
      (ServiceCompiler.reference (codec n κ encode)
        (interface initial terminal ideal) p s).map some :=
  impl.linked_law .simulate input retained (ports initial terminal ideal)
    (matches_service initial terminal ideal encode) s

theorem linked_run
    (impl : ServiceCompiler.Implements (codec n κ encode) code room fuel (.initial () input) p)
    (s : Private) :
    ((linked initial terminal ideal code input fuel s).map ServiceCompiler.read).map
      (Option.map visible) =
      (p.run (idealWorld ideal initial terminal) s).map (some ∘ typed encode) := by
  rw [linked_joint initial terminal ideal impl, PMF.map_comp]
  have h := congrArg (PMF.map some) (reference_visible initial terminal ideal encode p s)
  rw [PMF.map_comp, PMF.map_comp] at h
  exact h

theorem linked_resources
    (impl : ServiceCompiler.Implements (codec n κ encode) code room fuel (.initial () input) p)
    (s : Private) (out : Option (ServiceCompiler.Finish Private Message Answer))
    (hs : out ∈ (linked initial terminal ideal code input fuel s).support) :
    ∃ f, out = some f ∧ ServiceCompiler.Within (limits n κ (s.1.length +
        fuel) room) room fuel f := by
  rw [linked, ServiceCompiler.run_link] at hs
  exact impl.resources (contract initial terminal ideal encode (s.1.length +
      fuel) room) s le_rfl out hs

/-- Every intermediate stack state reached from any supported caller
prefix fits in the stated joint storage bound, including the suspended
caller. This uses no per-call validity or space hypothesis. -/
theorem linked_peak
    (impl : ServiceCompiler.Implements (codec n κ encode) code room fuel (.initial () input) p)
    {s current : Private} {t : Nat} {frame : ServiceCompiler.Frame}
    (path : ServiceCompiler.Reached code (handler initial terminal ideal) fuel (.initial () input)
      s (t + 1) frame current)
    {machine : Machine.Configuration} {raw : List Bool}
    (step : transition code frame = .oracleCall machine (false :: raw))
    (elapsed : Nat) (within : elapsed ≤ budget n κ current.1.length raw.length)
    (runtime : Runtime State)
    (hs : runtime ∈ (TimedExecution.eval (tick (bitOracle ideal)) elapsed
      (.dispatch initial.toList terminal.toList (Stack.rows current.1) current.2 [] raw)).support) :
    ServiceCompiler.localSize frame + cells runtime ≤
      room + peak n κ (s.1.length + fuel) room 0 := by
  obtain ⟨⟨rest, hr⟩, hm⟩ := path.residual impl
    (contract initial terminal ideal encode (s.1.length + fuel) room) le_rfl
  change current.1.length + (t + 1) ≤ s.1.length + fuel at hm
  have hl := (ServiceCompiler.packet_length step).trans hr.frame_bound
  have h := peak_bound initial terminal ideal current.1 current.2 [] raw elapsed within runtime hs
  exact Nat.add_le_add hr.frame_bound
    (h.trans (peak_mono le_rfl le_rfl (by omega) hl le_rfl))

end Dual
end Foundation.Hash.Native.SimulatorUniform
