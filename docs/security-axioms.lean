import Foundation.Logic.Polygraph.FiniteConfluence
import Foundation.Crypto.Semantics.Machine.GeneratedEncryptionExactTime
import Foundation.Constructions.Symmetric.PRGPresented
import Foundation.Crypto.Semantics.Machine.ChooseRangeStatusGate
import Foundation.Crypto.Semantics.Machine.RetainedCopy
import Foundation.Crypto.Semantics.Oracle.OneUseXorInvocation
import Foundation.Crypto.Semantics.Oracle.OneUseBitInitialization
import Foundation.Crypto.Meta.Polygraph.Normalization
import Foundation.Crypto.Meta.Polygraph.FiniteHybrid
import Foundation.Crypto.Meta.Polygraph.UniformHybrid
import Foundation.Constructions.Symmetric.PRGPolygraph
import Foundation.Constructions.Symmetric.EncryptThenMAC.Polygraph
import Foundation.Constructions.Symmetric.EncryptThenMAC.ConcreteSecurity
import Foundation.Constructions.ElGamal.PrimeOrderLogic

-- Representative end-to-end consequences and the proof transformations
-- that justify preserving or weakening their guarantees.
#print axioms Foundation.Logic.Polygraph.Composition.Expr.terminating
#print axioms Foundation.Logic.Polygraph.Composition.Expr.confluent
#print axioms Foundation.Logic.Polygraph.Composition.Finite.localJoin
#print axioms Foundation.Logic.Polygraph.Composition.Finite.terminalCoherence
#print axioms CryptoLogic.Polygraph.Derivation.sound
#print axioms CryptoLogic.Polygraph.Derivation.bounded
#print axioms CryptoLogic.Polygraph.Derivation.loss_substitute
#print axioms CryptoLogic.Polygraph.Derivation.runWitnesses_emitted
#print axioms CryptoLogic.Polygraph.Derivation.tree_path
#print axioms CryptoLogic.Polygraph.Derivation.loss_path
#print axioms CryptoLogic.Polygraph.Derivation.witnesses_path
#print axioms CryptoLogic.Polygraph.Derivation.normalizePath
#print axioms CryptoLogic.General.FiniteHybrid.run
#print axioms CryptoLogic.General.FiniteHybrid.loss
#print axioms CryptoLogic.General.FiniteHybrid.bounded
#print axioms CryptoLogic.General.FiniteHybrid.bounded_uniform
#print axioms CryptoLogic.General.FiniteHybrid.secure
#print axioms CryptoLogic.General.FiniteHybrid.witnesses_edges
#print axioms CryptoLogic.General.FiniteHybrid.witnesses_budget
#print axioms CryptoLogic.General.FiniteHybrid.emitted_halts
#print axioms CryptoLogic.General.FiniteHybrid.total_budget
#print axioms CryptoLogic.Polygraph.FiniteHybrid.cell
#print axioms CryptoLogic.Polygraph.FiniteHybrid.bounded
#print axioms CryptoLogic.Polygraph.FiniteHybrid.bounded_zero
#print axioms CryptoLogic.Polygraph.FiniteHybrid.witnesses_emitted
#print axioms CryptoLogic.Polygraph.FiniteHybrid.witnesses_edges
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_bounded
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_negligible
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_resources
#print axioms Foundation.Symmetric.Generator.Logic.emitted_halts
#print axioms Foundation.Symmetric.Generator.Logic.emitted_output
#print axioms Foundation.Symmetric.Generator.Logic.emitted_realizes
#print axioms Foundation.Symmetric.Generator.Logic.emitted_queries
#print axioms Foundation.Symmetric.Generator.Presented.proof_arrow
#print axioms Foundation.Symmetric.Generator.Presented.twoRun
#print axioms Foundation.Symmetric.Generator.Presented.run
#print axioms Foundation.Symmetric.Generator.Presented.programs
#print axioms Foundation.Symmetric.Generator.Presented.twoLoss
#print axioms Foundation.Symmetric.Generator.Presented.twoBounded
#print axioms Foundation.Symmetric.Generator.Presented.loss
#print axioms Foundation.Symmetric.Generator.Presented.bounded
#print axioms Foundation.Symmetric.Generator.Presented.secure
#print axioms Foundation.Symmetric.Generator.Presented.twoExtract_emitted
#print axioms Foundation.Symmetric.Generator.Presented.extract_emitted
#print axioms Foundation.Symmetric.Generator.Presented.witnesses
#print axioms Foundation.Symmetric.Generator.Presented.twoWitnesses
#print axioms Foundation.Symmetric.Generator.Presented.runWitnesses
#print axioms Foundation.Symmetric.Generator.Polygraph.idealPad_eq
#print axioms Foundation.Symmetric.Generator.Polygraph.occurrences
#print axioms Foundation.Symmetric.Generator.Polygraph.run
#print axioms Foundation.Symmetric.Generator.Polygraph.loss
#print axioms Foundation.Symmetric.Generator.Polygraph.bounded
#print axioms Foundation.Symmetric.Generator.Polygraph.secure
#print axioms Foundation.Symmetric.Generator.Polygraph.runWitnesses_emitted
#print axioms Foundation.Symmetric.Generator.Polygraph.targetWitnesses_eq
#print axioms Foundation.Symmetric.Generator.Polygraph.run_eq_presented
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.code_preserved
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.loss_preserved
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.proof_loss
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.proof_codes
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.witnesses_preserved
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.bounded
#print axioms Foundation.Symmetric.EncryptThenMAC.ConcreteSecurity.source_bound
#print axioms Foundation.Symmetric.EncryptThenMAC.ConcreteSecurity.witness_security
#print axioms ElGamal.Logic.derivation_paths
#print axioms ElGamal.Logic.derivation_selected
#print axioms ElGamal.Logic.programs_run
#print axioms ElGamal.Logic.run
#print axioms ElGamal.Logic.interpreted_premise
#print axioms ElGamal.Logic.derivation_compiler_run
#print axioms ElGamal.Logic.runWitnesses
#print axioms ElGamal.Logic.emitted
#print axioms ElGamal.Logic.loss
#print axioms ElGamal.Logic.bounded_of_ddh
#print axioms ElGamal.Logic.secure_of_ddh
#print axioms ElGamal.Logic.extracted_program
#print axioms ElGamal.Logic.extracted_halts
#print axioms ElGamal.PrimeOrderRepresentation.secureINDCPA_of_secureDDH_logic
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_paths
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_compiler
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_compiler_run
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_programs
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_witnesses
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_halts
#print axioms Machine.ChooseRangeStatusGate.runs_from_compared_layout
#print axioms Machine.TypedNativeComposition.Link.appendEquivalent_firstArrival_fixed_time_of_sources
#print axioms Machine.GeneratedBlockEncryption.arrival_fixed_time
#print axioms Machine.GeneratedBlockEncryption.arrival_time_perfect_secrecy
#print axioms Machine.RetainedCopy.run
#print axioms Machine.RetainedCopy.key_restored
#print axioms Machine.RetainedCopy.key_bits
#print axioms Machine.RetainedCopy.output_bits
#print axioms Machine.RetainedCopy.joint_run
#print axioms Machine.RetainedCopy.reusable_run
#print axioms CryptoOracle.Interactive.OneUseXorResponse.distribution
#print axioms CryptoOracle.Interactive.OneUseXorInvocation.adaptive_resume
#print axioms CryptoOracle.Interactive.OneUseXorInvocation.run
#print axioms CryptoOracle.Interactive.OneUseBitInitialization.key_distribution
