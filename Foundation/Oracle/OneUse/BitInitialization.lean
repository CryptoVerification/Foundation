module

public import Foundation.Machine.Packet
public import Foundation.Machine.PrivateBitGeneration
public import Foundation.Oracle.OneUse.Initialization

/-!
# Initializing a private bit for one-use calls

Uniform private bit generation starts the actual one-use source at any width.
The initial attacker configuration is retained throughout initialization.
-/

@[expose] public section

namespace CryptoOracle.Interactive.OneUseBitInitialization
open Foundation (Bits)
open Foundation.Probability TimedExecution CryptoOracle.Interactive
universe u
variable {State : Type u} (native : Machine.Program) (code : Code) (oracle : BitOracle State)
    (caller : Configuration State)

noncomputable def initialization (width : Nat) :=
  OneUseInitialization.initialization native code oracle caller
    (Machine.PrivateBitGeneration.native width)
    Bits.toList (Machine.PrivateBitGeneration.halted width)
      (Machine.PrivateBitGeneration.tape width)
    (Machine.PrivateBitGeneration.read width) (Machine.PrivateBitGeneration.read_exit width)
    (fun _ => width) (fun _ key _ => by simp)
    (Machine.PrivateBitGeneration.decode width) (Machine.PrivateBitGeneration.decode_ofPacket width)

theorem budget (width : Nat) :
    (initialization native code oracle caller width).budget () = 6 * width + 5 := by
  unfold initialization
  rw [OneUseInitialization.budget]
  change (5 * width + 2) + width + 3 = _
  omega

theorem distribution (width : Nat) :
    ((initialization native code oracle caller width).costed ()).map
      (fun result => (initialization native code oracle caller width).exit () result.1) =
      (uniform (Bits width)).map (fun key => OneUseInitialization.Control.active
        (OneUseSource.Control.source false
          (Machine.Tape.ofPacket key.toList) caller)) := by
  unfold initialization
  rw [OneUseInitialization.distribution]
  rfl

/-- Initialization retains the sampled key, paired with the completed setup action. -/
theorem semantics (width : Nat) :
    (initialization native code oracle caller width).semantics () =
      (uniform (Bits width)).map (fun key => (key, ())) := by
  unfold initialization
  rw [OneUseInitialization.semantics]
  rfl

theorem key_distribution (width : Nat) :
    ((initialization native code oracle caller width).semantics ()).map Prod.fst =
      uniform (Bits width) := by
  rw [semantics, PMF.map_comp]
  change (uniform (Bits width)).map id = _
  rw [PMF.map_id]
end CryptoOracle.Interactive.OneUseBitInitialization
