import Foundation.Logic.Polygraph.FiniteConfluence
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
#print axioms CryptoLogic.Polygraph.FiniteHybrid.bounded
#print axioms CryptoLogic.Polygraph.FiniteHybrid.bounded_zero
#print axioms CryptoLogic.Polygraph.FiniteHybrid.witnesses_emitted
#print axioms CryptoLogic.Polygraph.FiniteHybrid.witnesses_legacy
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_bounded
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_negligible
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_resources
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
#print axioms ElGamal.Logic.secure_of_ddh
#print axioms ElGamal.Logic.extracted_halts
#print axioms ElGamal.PrimeOrderRepresentation.secureINDCPA_of_secureDDH_logic
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_halts
