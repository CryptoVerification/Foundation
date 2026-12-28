module

public import Foundation.Hash.Native.Simulator.UniformSpace
public import Foundation.Oracle.ServiceReachability
public import Foundation.Symmetric.SecretPrefixMAC.Costs

/-!
# Reachability and tape bounds for the MAC runtime

Cell bounds along arbitrary executions of the linked code, including
the suspended caller while the service runs. The handler's peak field is
a certified reservation, not a measurement of the final frame alone.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
open SimulatorUniform (uniformSpace uniformTime)
open SimulatorIdealService (bitOracle rawQuery)
open MergeJoint.Storage (ROM)
set_option maxHeartbeats 800000

variable {s : Settings} (p : Profile s) {F : InstanceFamily (source s)}
  {A : AdversaryFamily (source s) F} (W : (sourceRuntime p).Witness F A)
  {i : Nat} {key : Key (s.κ i)} {t : Nat} {frame : Frame}
  {st : Saved (s.κ i) (s.n i) (ROM (s.κ i) (s.n i))}

/-- Active frames of the caller after loading the emitted code. -/
def Active (image : Code) (i : Nat) (key : Key (s.κ i)) (t : Nat) (frame : Frame)
    (st : Saved (s.κ i) (s.n i) (ROM (s.κ i) (s.n i))) : Prop :=
  ∃ v code, load image = some (v, code) ∧ Reached code
    (ports (controller (s.initial i) (s.terminal i)) RandomOracle.oracle key v)
    (p.fuel i) (.initial () (input i)) ([], [], []) t frame st

theorem active_inv
    (path : Active p ((wholeReduction p).mapWitness F A W).code i key t frame st) :
    (∃ rest, Implements (wire (s.κ i) (s.n i)) W.code (p.room i) t frame rest) ∧
      st.1.length + t ≤ p.fuel i := by
  obtain ⟨v, code, he, path⟩ := path
  rw [code_eq, load_link, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact path.residual (W.realizes.1 i)
    ((controller_correct _ _).localBounds key (p.room i) (p.fuel i))
    (by change 0 + p.fuel i ≤ p.fuel i; omega)

theorem active_space
    (path : Active p ((wholeReduction p).mapWitness F A W).code i key t frame st) :
    localSize frame + (SimulatorLookup.tableBits st.1).length ≤ workSpace p i := by
  obtain ⟨⟨_, w⟩, ht⟩ := active_inv p W path
  rw [retained_length]
  have h := tableSize_mono (s.n i) (s.κ i) (show st.1.length ≤ p.fuel i by omega)
  refine Nat.add_le_add w.frame_bound ?_
  simp only [retained, allowance, limits]
  omega

variable {m : Machine.Configuration} {raw : Buffer}

theorem active_compression
    (path : Active p ((wholeReduction p).mapWitness F A W).code i key t frame st)
    (ready : transition W.code frame = .oracleCall m (false :: true :: raw)) :
    ∃ q : SimulatorIdealService.Key (s.n i) (s.κ i), raw = rawQuery q := by
  obtain ⟨⟨_, w⟩, _⟩ := active_inv p W path
  obtain ⟨q, hq⟩ := w.packet ready
  rcases q with (msg|msg)|q
  · simp [wire, queryWire] at hq
  · simp [wire, queryWire] at hq
  · exact ⟨q, (List.cons.inj hq).2⟩

/-- Even during a hash transfer nested inside an arbitrary compression
call the actual stacks and the caller fit under the same global bound.
The bound applies at every clock, not just when the controller stops. -/
theorem active_stack
    (path : Active p ((wholeReduction p).mapWitness F A W).code i key t frame st)
    (ready : transition W.code frame = .oracleCall m (false :: true :: raw))
    (elapsed : Nat) (within : elapsed ≤ uniformTime (s.n i) (s.κ i) st.1.length)
    (runtime : SimulatorUniform.Stack.Runtime (ROM (s.κ i) (s.n i)))
    (hr : runtime ∈ (TimedExecution.eval
      (SimulatorUniform.Stack.tick (bitOracle (n := s.n i) (κ := s.κ i) RandomOracle.oracle))
      elapsed (SimulatorUniform.Stack.begin (s.initial i).toList (s.terminal i).toList
        (SimulatorUniform.Stack.rows st.1) st.2.1 [] raw)).support) :
    SimulatorUniform.Stack.cells runtime ≤
      (controller (s.initial i) (s.terminal i)).peak st.1.length ∧
      localSize frame + SimulatorUniform.Stack.cells runtime ≤ workSpace p i := by
  obtain ⟨⟨_, w⟩, ht⟩ := active_inv p W path
  obtain ⟨q, rfl⟩ := active_compression p W path ready
  have h := SimulatorUniform.uniformCompression_space (s.initial i) (s.terminal i)
    RandomOracle.oracle st.1 st.2.1 q elapsed within runtime hr
  have hglobal := h.trans (SimulatorUniform.uniformSpace_mono le_rfl le_rfl
    (show st.1.length ≤ p.fuel i by omega))
  refine ⟨h, Nat.add_le_add w.frame_bound ?_⟩
  simp only [allowance, limits]
  omega

end Foundation.Symmetric.SecretPrefixMAC.Whole
