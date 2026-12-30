module

import Foundation.Logic.Polygraph.ResearchBoundedBasis
import Foundation.Crypto.Logic.Polygraph.ResearchMixedGuards
import Foundation.Examples.ResearchMixedCompiler
import Foundation.Examples.ResearchMixedCycles
import Foundation.Examples.ResearchResourceCompiler

#print axioms Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.BoundedBasis.compare
#print axioms Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.BoundedBasis.bounded_complete
#print axioms Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.BoundedBasis.pentagon_width
#print axioms Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.BoundedBasis.exchange_width
#print axioms Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.BoundedBasis.checkedCompare
#print axioms Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.BoundedBasis.checked_bound
#print axioms CryptoLogic.Polygraph.MixedCircuit.CircuitSyntax.erased_injective
#print axioms CryptoLogic.Polygraph.MixedCircuit.CircuitSyntax.decideBundle
#print axioms CryptoLogic.Polygraph.MixedCircuit.CircuitSyntax.decideCircuit
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.merge_smaller
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.saturate
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.lookup_key
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.agrees
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.fromClosed
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.build
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.solve_iff
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.fromList
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.search_iff
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.Example.reps
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.Ground.Example.noExpansion
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.step_roundtrip
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.roundtrip
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.lift
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.generate
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.step_guard
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.walk_guard
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.lift_guard
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.generate_support
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput.automatic_joint
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.step_value
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.path_value
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.short_equal
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.invariant
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.around_value
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.obstruction
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.fixed_catalogue
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.finite_catalogue
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.small_invariant
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.necessary
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.certify
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.exceeds
#print axioms Foundation.Examples.ResearchResourceCompiler.emit
#print axioms Foundation.Examples.ResearchResourceCompiler.time
#print axioms Foundation.Examples.ResearchResourceCompiler.polynomial_time
#print axioms Foundation.Examples.ResearchResourceCompiler.machine
#print axioms Foundation.Examples.ResearchResourceCompiler.run_append
#print axioms Foundation.Examples.ResearchResourceCompiler.correct
#print axioms Foundation.Examples.ResearchResourceCompiler.guarantee
#print axioms Foundation.Examples.ResearchResourceCompiler.compileCell
#print axioms Foundation.Examples.ResearchResourceCompiler.structural
#print axioms Foundation.Examples.ResearchResourceCompiler.MAC.extracted
#print axioms Foundation.Examples.ResearchResourceCompiler.MAC.higher
#print axioms Foundation.Examples.ResearchResourceCompiler.MAC.backend
#print axioms Foundation.Examples.ResearchResourceCompiler.MAC.separate_law
#print axioms Foundation.Examples.ResearchResourceCompiler.MAC.merge_preserves_time
#print axioms Foundation.Examples.ResearchResourceCompiler.MAC.mac_execution
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.MachineCompiler.frame_seq
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.MachineCompiler.Impl.seq
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.MachineCompiler.time
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.MachineCompiler.compile
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.MachineCompiler.Impl.returnsBy
#print axioms CryptoLogic.Polygraph.MixedCircuit.Stateful.MachineCompiler.compilePair
