module

import Foundation.Examples.InteractiveStructuredCodeEncoding

#print axioms CryptoOracle.Interactive.StructuredCodeStorage.roundtrip
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.native_tag
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.call_tag
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.call_ne_native
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.jump_length
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.branch_length
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.code_length
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.append_length
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.append_cap
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.count_cap_le
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.cap_le_of_targets
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.length_le_of_targets
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.relocationCost_le
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.instruction_relocation
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.relocated_length
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.host_length
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.host_length_le
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.native_cap
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.native_code_length
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.bound_family
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.family_peak

#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialCode.of_targets
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialCode.encoded
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialCode.iff_encoded
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialCode.append
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialCode.relocate
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialCode.host
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialCode.compiler_length
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialCode.compiled

#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialProgram.encoded
#print axioms CryptoOracle.Interactive.StructuredCodeStorage.PolynomialProgram.native

#print axioms CryptoOracle.Interactive.StructuredPrivateStorage.codeBits_le
#print axioms CryptoOracle.Interactive.StructuredPrivateStorage.complete_length
#print axioms CryptoOracle.Interactive.StructuredPrivateStorage.peak
#print axioms CryptoOracle.Interactive.StructuredPrivateStorage.bound_family

#print axioms CryptoOracle.Interactive.PacketResponseResources.increment_family
#print axioms CryptoOracle.Interactive.PacketResponseResources.bitBoundWith_family
#print axioms CryptoOracle.Interactive.PacketResponseResources.bitBound_family

#print axioms Foundation.Hash.Native.Structured.straight_cap
#print axioms Foundation.Hash.Native.Structured.compression_cap
#print axioms Foundation.Hash.Native.Structured.iteration_cap
#print axioms Foundation.Hash.Native.Structured.iteration_length
#print axioms Foundation.Hash.Native.Structured.prefixFree_cap
#print axioms Foundation.Hash.Native.Structured.prefixFree_length
#print axioms Foundation.Hash.Native.Structured.prefixFree_polynomial
#print axioms Foundation.Hash.Native.Structured.copy_cap
#print axioms Foundation.Hash.Native.Structured.loop_cap
#print axioms Foundation.Hash.Native.Structured.runtime_cap
#print axioms Foundation.Hash.Native.Structured.runtime_polynomial
#print axioms Foundation.Hash.Native.Structured.linked_polynomial
#print axioms Foundation.Hash.Native.Structured.specialized_peak
#print axioms Foundation.Hash.Native.Structured.specialized_polynomial
#print axioms Foundation.Hash.Native.Structured.world_peak
#print axioms Foundation.Hash.Native.Structured.service_peak
#print axioms Foundation.Hash.Native.Structured.world_polynomial

#print axioms CryptoOracle.Interactive.Examples.Structured.decode_call
#print axioms CryptoOracle.Interactive.Examples.Structured.decode_halt
#print axioms CryptoOracle.Interactive.Examples.Structured.decode_caller
#print axioms CryptoOracle.Interactive.Examples.Structured.malformed
#print axioms CryptoOracle.Interactive.Examples.Structured.measured
#print axioms CryptoOracle.Interactive.Examples.Structured.moved_three
#print axioms CryptoOracle.Interactive.Examples.Structured.linked
#print axioms CryptoOracle.Interactive.Examples.Structured.single_jump
#print axioms CryptoOracle.Interactive.Examples.Structured.jumps
#print axioms CryptoOracle.Interactive.Examples.Structured.family
