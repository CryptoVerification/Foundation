module

public import Foundation.Machine.PreparedXor
public import Foundation.Oracle.OneUse.Preparation

/-!
# Computing a one-use XOR response

Arbitrary-width XOR from separate physical operands to a resumed caller.
The key is still supplied in the private store; key generation is separate.
-/

@[expose] public section

namespace CryptoOracle.Interactive.OneUseXorResponse
open Foundation (Bits)
open Foundation.Probability TimedExecution CryptoOracle.Interactive
open Machine.OneTimePad.Prepared
universe u
variable {State : Type u} (code : Code) (oracle : BitOracle State) (saved : Machine.Configuration)
    (state : State) (trace : List (List Bool × List Bool)) (request : List Bool)

noncomputable def response (input : Machine.PairPreparation.Input) :=
  OneUseSource.preparedResponse code oracle saved state trace request listProcedure id
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ machine => machine.outputBits) (fun _ output => finish_output _ output [])
    (fun input => input.first.length)
    (fun input output h => by
      change output ∈ (PMF.pure (Bits.xorList input.first input.second)).support at h
      rw [PMF.mem_support_pure_iff] at h
      subst output
      exact le_of_eq (Bits.xorList_length_left input.first input.second input.sameLength))
    input input (by rfl)

theorem budget (input : Machine.PairPreparation.Input) :
    (response code oracle saved state trace request input).budget () =
      31 * input.first.length + 29 := by
  unfold response
  erw [OneUseSource.preparedResponse_budget]
  change 12 * input.first.length + (8 * input.first.length + 2) + 11 * input.first.length + 27 = _
  omega

theorem semantics (input : Machine.PairPreparation.Input) :
    (response code oracle saved state trace request input).semantics () =
      PMF.pure (((input, ()), ()), OneUseSource.nativeResult input
        (Bits.xorList input.first input.second)) := by
  unfold response
  erw [OneUseSource.preparedResponse_semantics]
  simp [listProcedure, Machine.Procedure.ofFixed, Procedure.ofFixed, PMF.pure_map]

theorem distribution (input : Machine.PairPreparation.Input) :
    ((response code oracle saved state trace request input).costed ()).map
      (fun result => (response code oracle saved state trace request input).exit () result.1) =
      PMF.pure (OneUseSource.Control.source true
        (Machine.PairPreparation.operand [] input.first input.firstTail)
        (NativeCallback.resumed saved state trace request
          (true :: Bits.xorList input.first input.second))) := by
  unfold response
  erw [OneUseSource.preparedResponse_distribution]
  simp [listProcedure, Machine.Procedure.ofFixed, Procedure.ofFixed, PMF.pure_map]
end CryptoOracle.Interactive.OneUseXorResponse
