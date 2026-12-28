module

public import Foundation.Crypto.Logic.Polygraph.GameFrames
public import Foundation.Crypto.Logic.Polygraph.GeneralInfiniteCorrelatedRecovery

/-!
# A correlated frame with an infinite register

The infinite correlated register from PR #17, tested on the actual
pair of native-state paths. The budget applies to every Boolean observation
of the joint source and target including the retained register.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.Experiment.GeneralInfiniteCorrelatedRecovery

open Foundation.Probability GeneralNativeRecoveryCells GeneralNativeCorrelatedRecovery
open CorrelatedGameFrames
open scoped ENNReal

noncomputable section

variable (r : Fin 95) (message : Bool) (beforePc afterPc : Nat)
  (event : Fin 5 → Prop) (test : Nat × Bool → Prop)

def nativePath :=
  lift (sourceFrame message event context) (targetFrame message afterPc event context) test
    (.step (nativeStep r message beforePc afterPc event))
    (native_compatible r message beforePc afterPc event context)

def stationaryPath :=
  lift (sourceFrame message event context) (targetFrame message afterPc event context) test
    (.step (stationaryStep r message afterPc event))
    (stationary_compatible r message afterPc event context)

theorem native_observer_bound :
    ObserverBound (fun _ => True)
      (nativePath r message beforePc afterPc event test).arrow.coupling.joint
      (stationaryPath r message afterPc event test).arrow.coupling.joint (budget r) :=
  ((GameCoherence.approx_iff_observers (nativePath r message beforePc afterPc event test)
    (stationaryPath r message afterPc event test) (budget r)).mp
      ⟨infiniteCell r message beforePc afterPc event test⟩).1

theorem native_frame_distance :
    edist (nativePath r message beforePc afterPc event test).arrow
      (stationaryPath r message afterPc event test).arrow =
    edist (GameCoherence.Path.step (nativeStep r message beforePc afterPc event)).arrow
      (GameCoherence.Path.step (stationaryStep r message afterPc event)).arrow :=
  framed_distance r message beforePc afterPc event context test

end
end CryptoLogic.Polygraph.Experiment.GeneralInfiniteCorrelatedRecovery
