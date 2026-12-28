module

public import Foundation.Hash.Native.Simulator.Uniform
public import Foundation.Symmetric.SecretPrefixMAC.Runtime
public import Foundation.Symmetric.SecretPrefixMAC.Storage

/-!
# Joint resource measurements for secret-prefix MAC executions

All resources, the submission, and the result of verification are
observed on one sample. The joint encoding includes even the private
challenger data. Time is charged in caller and service transitions, with
one further external operation for the verifier.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
open MergeJoint.Storage (ROM)
open SimulatorUniform (uniformCompressionCosted uniformSpace uniformTime)
set_option maxHeartbeats 800000

variable {κ n : Nat}

noncomputable def controller (initial : Bits n) (terminal : Bits κ) : Engine κ n (ROM κ n) :=
  ⟨uniformCompressionCosted initial terminal RandomOracle.oracle, uniformSpace n κ⟩

theorem controller_correct (initial : Bits n) (terminal : Bits κ) :
    Correct (controller initial terminal) RandomOracle.oracle initial terminal where
  law := SimulatorUniform.uniformCompressionCosted_eq initial terminal RandomOracle.oracle
  time := SimulatorUniform.uniformCompression_bound initial terminal RandomOracle.oracle
  space _ := le_rfl

abbrev Sample (κ n : Nat) :=
  Option (Completed κ n (ROM κ n)) × Option (Verified κ n (ROM κ n))

/-- Keep the measured worker frame alongside the verification performed
on exactly that frame. No extra execution is sampled. -/
noncomputable def measured (initial : Bits n) (terminal : Bits κ)
    (image : Code) (tape : Buffer) (fuel : Nat) : PMF (Sample κ n) :=
  (keygen κ).bind fun key =>
    (execution (controller initial terminal) RandomOracle.oracle key image
      tape fuel []).bind fun f =>
      (check RandomOracle.oracle key (read f)).map (Prod.mk f)

theorem measured_verified (initial : Bits n) (terminal : Bits κ)
    (image : Code) (tape : Buffer) (fuel : Nat) :
    (measured initial terminal image tape fuel).map Prod.snd =
      verified (controller initial terminal) RandomOracle.oracle image tape fuel [] := by
  simp only [measured, verified, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  congr 1
  funext key
  congr 1
  funext f
  exact PMF.map_id _

private theorem check_prior (key : Key κ) (f : Completed κ n (ROM κ n))
    (v : Verified κ n (ROM κ n))
    (h : some v ∈ (check RandomOracle.oracle key (read (some f))).support) :
    v.prior = f.toObservation := by
  change some v ∈ (check RandomOracle.oracle key (some f.toObservation)).support at h
  simp only [check] at h
  split at h
  · simp at h
  · rw [PMF.mem_support_map_iff] at h
    obtain ⟨r, _, eq⟩ := h
    rw [← Option.some.inj eq]

variable {s : Settings} (p : Profile s)

def allowance (i : Nat) := limits (s.κ i) (s.n i) (p.room i) (p.fuel i)
def duration (i : Nat) := p.fuel i * ((allowance p i).time + 1) + 1
def workSpace (i : Nat) := p.room i + (allowance p i).peak
def transferred (i : Nat) := p.fuel i * (allowance p i).traffic
def historySpace (i : Nat) := MergeJoint.Storage.bound (s.κ i) (s.n i)
  (s.hashLength i) (s.messageLength i) (s.qH i) (s.qT i) (s.qC i) (p.room i)
def storage (image : Code) (i : Nat) :=
  encoded image + inputLength s i + workSpace p i + transferred p i + historySpace p i

/-- In addition to the active worker and service storage, allow for a
complete copy of the lower traffic and the jointly checked record. -/
def footprint (image : Code) (i : Nat) (f : Completed (s.κ i) (s.n i) (ROM (s.κ i) (s.n i)))
    (j : MergeJoint.Joint (s.κ i) (s.n i) (ROM (s.κ i) (s.n i))) :=
  encoded image + inputLength s i + f.peak + traffic entryCost f.calls +
    ((MergeJoint.Storage.jointEncoding (s.κ i) (s.n i)).encode j).length

/-- Pointwise bounds hold for every sample, including a rejected or
overlong submission. The final check adds one call even in this case. -/
def MeasuredWithin (image : Code) (i : Nat) : Prop :=
  ∀ o ∈ (measured (s.initial i) (s.terminal i) image (input i) (p.fuel i)).support,
    ∃ f j, o = (some f, some (pack j)) ∧ f.toObservation = (pack j).prior ∧
      Within (allowance p i) (p.room i) (p.fuel i) f ∧
      f.time + 1 ≤ duration p i ∧ footprint (s := s) image i f j ≤ storage p image i ∧
      f.rounds.length ≤ s.qH i + s.qT i + s.qC i ∧
      f.calls.countP (fun e => e.1.isLeft) ≤ s.qH i + s.qC i ∧
      f.calls.countP (fun e => e.1.isRight) ≤ s.qT i ∧
      f.calls.length + 1 ≤ queries s i

variable {F : InstanceFamily (source s)} {A : AdversaryFamily (source s) F}

theorem measured_within {code : Code} (h : ImplementsFamily p A code) (i : Nat) :
    MeasuredWithin p (link .simulate code) i := by
  intro o ho
  have C := controller_correct (s.initial i) (s.terminal i)
  have hv : o.2 ∈ (verified (controller (s.initial i) (s.terminal i)) RandomOracle.oracle
      (link .simulate code) (input i) (p.fuel i) []).support := by
    rw [← measured_verified, PMF.mem_support_map_iff]
    exact ⟨o, ho, rfl⟩
  obtain ⟨v, ev, counts⟩ := C.queries (h i) (A i).property [] o.2 hv
  rw [C.checked_law (h i) [], PMF.mem_support_map_iff] at hv
  obtain ⟨j, hj, ej⟩ := hv
  have he : pack j = v := Option.some.inj (ej.trans ev)
  subst v
  rw [measured, PMF.mem_support_bind_iff] at ho
  obtain ⟨key, _, hm⟩ := ho
  rw [PMF.mem_support_bind_iff] at hm
  obtain ⟨frame, hf, hc⟩ := hm
  obtain ⟨f, rfl, ok⟩ := C.resources (h i) key [] frame hf
  rw [PMF.mem_support_map_iff] at hc
  obtain ⟨verifiedFrame, hvf, rfl⟩ := hc
  change verifiedFrame = some (pack j) at ev
  subst verifiedFrame
  have prior := check_prior key f (pack j) hvf
  have hjb := MergeJoint.Storage.joint_bound (A i).property (s.initial i) (s.terminal i) j hj
    (joint_answer_length (h i) j [] hj)
  refine ⟨f, j, rfl, prior.symm, ok, Nat.succ_le_succ ok.elapsed, ?_, ?_⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left ok.storage _) ok.bits) hjb
  · rw [prior] at counts
    exact counts

end Foundation.Symmetric.SecretPrefixMAC.Whole
