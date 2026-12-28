module

import all Foundation.Machine.Binary.PowerExternalWidth
import all Foundation.Machine.Binary.PowerIsOne
import all Foundation.Machine.Binary.PowerLoop
import all Foundation.Machine.Binary.PowerPadded
import all Foundation.Machine.Binary.PowerProgram
import all Foundation.Machine.Binary.ProductExternalWidth
import all Foundation.Machine.Binary.ProductLoop
import all Foundation.Machine.Binary.ProductPadded
import all Foundation.Machine.Binary.ProductPhase
import all Foundation.Machine.Binary.ProductProgram
import all Foundation.Machine.Binary.ProductSelection
import all Foundation.Machine.Binary.WorkspacePreparation
import all Foundation.Machine.Choose.AcceptedOutput
import all Foundation.Machine.Choose.CandidatePower
import all Foundation.Machine.Choose.CandidatePowerPreparation
import all Foundation.Machine.Choose.CheckContinuation
import all Foundation.Machine.Choose.DecisionOutput
import all Foundation.Machine.Choose.DefaultOutput
import all Foundation.Machine.Choose.FirstRangePreparation
import all Foundation.Machine.Choose.OuterGuard
import all Foundation.Machine.Choose.PowerReset
import all Foundation.Machine.Choose.PowerResponseEntry
import all Foundation.Machine.Choose.RangeDecision
import all Foundation.Machine.Choose.RangePreparation
import all Foundation.Machine.Choose.RangeValidation
import all Foundation.Machine.Choose.RequestPreparation
import all Foundation.Machine.Choose.SafeValidation
import all Foundation.Machine.Choose.SavedCheck
import all Foundation.Machine.Choose.SecondRangeCheck
import all Foundation.Machine.Choose.SecondWidthCheck
import all Foundation.Machine.Choose.TwoRanges
import all Foundation.Machine.Choose.WidthDecision
import all Foundation.Machine.Choose.WorkspaceClear
import all Foundation.Machine.DuplicateDelimitedOutput
import all Foundation.Machine.Framed.ChooseDefaultOutput
import all Foundation.Machine.Framed.ChooseFirstPower
import all Foundation.Machine.Framed.ChooseSecondPower
import all Foundation.Machine.Framed.ExponentPreparation
import all Foundation.Machine.Framed.FirstColumnPreparation
import all Foundation.Machine.Framed.InstanceColumnPreparation
import all Foundation.Machine.Framed.ProductColumns
import all Foundation.Machine.Framed.ProductInput
import all Foundation.Machine.Framed.ProductMultiply
import all Foundation.Machine.Framed.ProductSafeMultiply
import all Foundation.Machine.Guarded.Output
import all Foundation.Machine.InstanceExponentCopy
import all Foundation.Machine.InstanceGeneratorIsolation
import all Foundation.Machine.OutputColumnRewind
import all Foundation.Machine.OutputIsOne
import all Foundation.Machine.ProductColumnTransfer

public import Foundation.ElGamal.PrimeOrderLogic
public import Foundation.Machine.ReifyCompactProgram

/-!
# Compact code for prime-order ElGamal

Reification inspects private program layouts at elaboration time. The resulting certified
views hide these details and expose lengths and lookup through the compact program API.
-/

@[expose] public section

namespace ElGamal.PrimeOrderRepresentation

open Machine

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Fixed normalizer code, retained as shared certified blocks. -/
@[no_expose] def compactNormalizer : CompactProgram ChooseSafeValidation.program := by
  compact_program

/-- Fixed multiplication code, without expanding its guarded blocks. -/
@[no_expose] def compactMultiplier : CompactProgram FramedProductSafeMultiply.program := by
  compact_program

/-- The same concrete compiler, applied to a shared source representation.
The explicit source program remains only in the type and erased certificates. -/
@[macro_inline] def compactCompile {source : Program} (code : CompactProgram source) :
    CompactProgram (logicCompiler.run source) := by
  compact_program [compactNormalizer, compactMultiplier]

/-- Full concrete code for an empty source, useful for exact size diagnostics. -/
def compactEmptyCode : CompactProgram (logicCompiler.run []) :=
  compactCompile (CompactProgram.literal [])

theorem compactCompile_length {source : Program} (code : CompactProgram source) :
    (compactCompile code).length = 136 * code.length +
      68 * compactNormalizer.length + 68 * compactMultiplier.length + 1764 := by
  rw [(compactCompile code).length_eq,
    logicCompiler, ProgramCompiler.run, ProgramCompiler.run,
    ProgramCompiler.run_chooseChallenge]
  rw [GuardedCompiler.chooseChallengeGuessCompile_length,
    ← code.length_eq, ← compactNormalizer.length_eq, ← compactMultiplier.length_eq]
  omega

/-- Every instruction of the shared output is the exact instruction emitted by
logical extraction. No approximation or different simulator is introduced. -/
theorem compactCompile_lookup {source : Program} (code : CompactProgram source) (pc : Nat) :
    (compactCompile code).lookup pc = (logicCompiler.run source)[pc]? :=
  (compactCompile code).lookup_eq pc

end ElGamal.PrimeOrderRepresentation
