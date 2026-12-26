import Foundation.Examples.GeneralExecution
import Foundation.Examples.HeterogeneousWholeOracleAttack
import Foundation.Crypto.Logic.General.Backends
import Foundation.Constructions.Symmetric.SecretPrefixMACMergeCompression
import Foundation.Constructions.Symmetric.SecretPrefixMACSource
import Foundation.Examples.ServiceCaller

#print axioms CryptoOracle.WholeRuntime.Witness.admissible
#print axioms CryptoOracle.WholeRuntime.admissible_iff_nonempty
#print axioms CryptoOracle.WholeRuntime.ofPredicates
#print axioms CryptoOracle.WholeRuntime.WholeReduction.compiler_executes
#print axioms CryptoOracle.WholeRuntime.WholeReduction.realizes_emitted
#print axioms CryptoOracle.WholeRuntime.WholeReduction.preserves
#print axioms CryptoOracle.WholeRuntime.WholeReduction.bounded
#print axioms CryptoOracle.WholeRuntime.WholeReduction.secure
#print axioms CryptoOracle.WholeRuntime.WholeReduction.comp_emitted
#print axioms CryptoOracle.WholeInterface.runtime
#print axioms CryptoOracle.WholeWitness.runtimeEquiv
#print axioms CryptoOracle.WholeReduction.runtimeEquiv
#print axioms CryptoOracle.WholeReduction.toRuntime_mapWitness
#print axioms CryptoOracle.WholeReduction.toRuntime_id
#print axioms CryptoOracle.WholeReduction.toRuntime_comp
#print axioms CryptoLogic.General.Backends.runtimeObject
#print axioms CryptoLogic.General.Backends.Interactive.runtimeEquiv
#print axioms CryptoLogic.General.Backends.Interactive.Runtime.reduction
#print axioms CryptoLogic.General.Backends.Interactive.Protocol.reduction
#print axioms CryptoLogic.General.Backends.Interactive.reduction_mapWitness
#print axioms CryptoLogic.General.Backends.Interactive.reduction_compiler
#print axioms CryptoLogic.General.Backends.Interactive.reduction_comp_run
#print axioms CryptoLogic.General.Backends.Interactive.reduction_comp_witness
#print axioms CryptoLogic.General.Backends.Interactive.reduction_protocol
#print axioms CryptoLogic.General.Backends.Interactive.witness_original

#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.merge_compression
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.decode_encode
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.calls_encode
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.handler_matches
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.reference_run
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.read_eq
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.run_eq
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.resources
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.full_execution
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.game_eq
#print axioms Foundation.Symmetric.SecretPrefixMAC.Whole.Source.constructed_eq
#print axioms Foundation.Examples.ServiceCaller.space_polynomial
#print axioms Foundation.Examples.ServiceCaller.answer_nil
#print axioms Foundation.Examples.ServiceCaller.free_budget
#print axioms Foundation.Examples.ServiceCaller.once_budget
#print axioms Foundation.Examples.ServiceCaller.free_implements
#print axioms Foundation.Examples.ServiceCaller.once_implements
#print axioms Foundation.Examples.ServiceCaller.onceFuel_polynomial
#print axioms Foundation.Examples.ServiceCaller.onceSpace_polynomial
#print axioms Foundation.Examples.ServiceCaller.freeSpace_polynomial
#print axioms Foundation.Examples.ServiceCaller.once_family
