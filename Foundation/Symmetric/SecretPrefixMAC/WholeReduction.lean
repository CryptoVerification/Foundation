module

public import Foundation.Symmetric.SecretPrefixMAC.Logic
public import Foundation.Symmetric.SecretPrefixMAC.Measures

/-!
# The complete code transformation for secret-prefix MACs

The MAC code transformation. The only premise about an implementation
is an operational witness for the original caller. The target machine is
the fixed vector loader with the width-independent stack controller.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
open MergeJoint.Storage (ROM)
set_option maxHeartbeats 800000

variable {s : Settings} (p : Profile s)

noncomputable def targetRuntime : WholeRuntime (target s) where
  ExecutesWithin _ image :=
    (∀ i key out, out ∈ (execution (controller (s.initial i) (s.terminal i))
      RandomOracle.oracle key image (input i) (p.fuel i) []).support →
      ∃ f, out = some f ∧ Within (allowance p i) (p.room i) (p.fuel i) f) ∧
      ∀ i, MeasuredWithin p image i
  Realizes _ B image :=
    (∀ i key, observed (controller (s.initial i) (s.terminal i)) RandomOracle.oracle key
      image (input i) (p.fuel i) [] =
        ((B i).val.run (oracle RandomOracle.oracle key) ([], [])).map some) ∧
    ∀ i, (verified (controller (s.initial i) (s.terminal i)) RandomOracle.oracle
      image (input i) (p.fuel i) []).map (wins (s.messageLimit i)) =
        romGame (s.messageLimit i) (B i).val

/-- The code is fixed before the parameter, key and random bits are
chosen. The service selector occupies one static instruction slot. -/
noncomputable def wholeReduction :
    WholeRuntime.WholeReduction (reduction s) (sourceRuntime p) (targetRuntime p) where
  compiler := ServiceCompiler.compiler .simulate
  mapWitness _ _ W := {
    code := link .simulate W.code
    executes := ⟨fun i key =>
      (controller_correct (s.initial i) (s.terminal i)).resources (W.realizes.1 i) key [],
      measured_within p W.realizes.1⟩
    realizes := ⟨fun i key =>
      (controller_correct (s.initial i) (s.terminal i)).realizes (W.realizes.1 i) key [],
      fun i => (controller_correct (s.initial i) (s.terminal i)).game (W.realizes.1 i) [] _⟩
  }
  code_eq _ _ _ := rfl

theorem compiler_eq :
    (wholeReduction p).compiler = ServiceCompiler.compiler .simulate := rfl

theorem preserves :
    (reduction s).PreservesAdmissibility (sourceRuntime p).adversaries
      (targetRuntime p).adversaries := (wholeReduction p).preserves

variable {F : InstanceFamily (source s)} {A : AdversaryFamily (source s) F}
  (W : (sourceRuntime p).Witness F A)

theorem code_eq :
    ((wholeReduction p).mapWitness F A W).code = link .simulate W.code := rfl

/-- The observable law includes the checked submission, both histories,
the prior saved table, the actual key, and both ROM snapshots. -/
theorem emitted_joint (i : Nat) :
    (measured (s.initial i) (s.terminal i) ((wholeReduction p).mapWitness F A W).code
      (input i) (p.fuel i)).map Prod.snd =
      (MergeJoint.jointGame RandomOracle.oracle (s.initial i) (s.terminal i)
        [] [] (A i).val).map (some ∘ pack) := by
  rw [measured_verified, code_eq]
  exact (controller_correct _ _).checked_law (W.realizes.1 i) []

theorem emitted_bounds (i : Nat) :
    MeasuredWithin p ((wholeReduction p).mapWitness F A W).code i :=
  ((wholeReduction p).mapWitness F A W).executes.2 i

/-- Interpretation in the same certified logic as the other interactive
reductions. Its code projection is independent of the growth argument. -/
noncomputable def certified (h : Growth s) :=
  Logic.interpretation (wholeReduction p) (compiler_eq p) (loss_of_growth s h)

theorem certified_bound (h : Growth s) :
    BoundedByOnWithin (source s) (sourceRuntime p).adversaries family
      (fun i => romBound s i + error s i) :=
  Logic.concrete (wholeReduction p) (compiler_eq p) (loss_of_growth s h)

theorem certified_secure (h : Growth s) (hk : ∀ᶠ i in Filter.atTop, i ≤ s.κ i) :
    SecureOnWithin (source s) (sourceRuntime p).adversaries family :=
  Logic.secure_of_growth (wholeReduction p) (compiler_eq p) h hk

end Foundation.Symmetric.SecretPrefixMAC.Whole
