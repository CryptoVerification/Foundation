module

import Foundation.Crypto
import Foundation.Crypto.Logic.Polygraph.ComputationalCategory
import Foundation.Crypto.Logic.Polygraph.GameProofComputational
import Foundation.Crypto.Logic.Polygraph.GameProofQuantitative
import Foundation.Crypto.Meta.General.CertifiedPipeline
import Foundation.Crypto.Meta.General.RefinementCategory
import Foundation.Crypto.Meta.General.RegisteredPaths
import Foundation.Crypto.Representation
import Foundation.Crypto.Semantics.TimedBudgetCategory
import Foundation.Examples.Categorical
import Foundation.Examples.CategoricalFrames
import Foundation.Examples.GeneralResources
import Foundation.Examples.MachineResourceReduction
import Foundation.Examples.RegisteredPaths
import Foundation.Logic.SharedCategory
import Foundation.Probability.Measurable
import Foundation.Probability.Relation
import Foundation.Symmetric.OneTimePad.Native

-- Run with `lake env lean docs/categorical-axioms.lean` after `lake build Foundation.All Foundation.Examples`.
-- Inspect the transitive axiom dependencies of the constructions and examples.

#print axioms Foundation.Logic.Pred.existentialAdjunction
#print axioms Foundation.Logic.Pred.universalAdjunction
#print axioms Foundation.Logic.Pred.beckChevalley
#print axioms Foundation.Logic.Pred.frobenius
#print axioms Foundation.Logic.Context.relabel
#print axioms Foundation.Logic.Context.relabel_cancel
#print axioms Foundation.Logic.Context.finiteProducts
#print axioms Foundation.Logic.Context.tensor_eq_pair
#print axioms Foundation.Logic.Model.preservesFiniteProducts
#print axioms Foundation.Logic.Translation.terms
#print axioms Foundation.Logic.Translation.comp_forest
#print axioms Foundation.Logic.Translation.preservesFiniteProducts
#print axioms Foundation.Logic.Derivation.denote_substitute
#print axioms Foundation.Logic.Model.homEquiv
#print axioms Foundation.Logic.Model.liftedIso
#print axioms Foundation.Logic.Model.productEquivalence
#print axioms Foundation.Logic.ProductModels.reconstruction
#print axioms Foundation.Logic.Context.representation
#print axioms Foundation.Logic.Context.recover_comp
#print axioms Crypto.Proof.hyp
#print axioms Crypto.Proof.step
#print axioms Crypto.Proof.unary
#print axioms Crypto.Proof.binary
#print axioms Crypto.Context.diagonal
#print axioms Crypto.Proof.contract
#print axioms Crypto.Proof.contract_arrow
#print axioms Crypto.Plan.run_reindex
#print axioms Crypto.Proof.run_contract
#print axioms Crypto.Diagram.toProof_ofProof
#print axioms Crypto.Diagram.toProof_unary
#print axioms Crypto.Diagram.toProof_step
#print axioms Crypto.Diagram.toProof_binary
#print axioms Crypto.Diagram.toProof_substitute
#print axioms Crypto.Diagram.cell_eq_arrow
#print axioms Crypto.Diagram.run_ofProof
#print axioms Crypto.Diagram.loss_ofProof
#print axioms Crypto.Diagram.runWitnesses_ofProof
#print axioms Crypto.Model.unit
#print axioms Crypto.Model.symbolic
#print axioms Crypto.Model.sound₂
#print axioms Crypto.Model.bounded₂
#print axioms Foundation.Bits.toList_xor
#print axioms Foundation.Bits.xorList_length_left
#print axioms Foundation.Bits.xorList_length_right
#print axioms Foundation.Bits.uniform_xor_right
#print axioms Crypto.naturalEquiv
#print axioms Crypto.natural_cut
#print axioms Crypto.natural_plan
#print axioms Crypto.natural_loss
#print axioms Crypto.natural_witnesses
#print axioms Crypto.derivable_iff_all_models
#print axioms CryptoLogic.Problem.secure_eq_forall
#print axioms CryptoLogic.Problem.secure_pull
#print axioms CryptoLogic.Problem.bounded_pull
#print axioms CryptoLogic.General.Registered.path_reify
#print axioms CryptoLogic.General.Registered.path_surjective
#print axioms CryptoLogic.General.Registered.path_program
#print axioms CryptoLogic.General.Registered.path_certificate
#print axioms CryptoLogic.General.Registered.path_problem
#print axioms CryptoLogic.General.Registered.path_witness
#print axioms CryptoLogic.General.Registered.emitted
#print axioms CryptoLogic.General.Registered.single_iff_path
#print axioms Crypto.Plan.paths_pos
#print axioms CryptoLogic.General.Tree.single_path
#print axioms Crypto.Model.tree_plan
#print axioms Crypto.Model.single_output
#print axioms Crypto.Model.secure_of_single
#print axioms CryptoLogic.Examples.compile
#print axioms CryptoLogic.Examples.emitted
#print axioms CryptoLogic.Examples.budget
#print axioms CryptoLogic.Examples.selected_secure
#print axioms CryptoLogic.Examples.cut_run
#print axioms CryptoLogic.Examples.cut_budget
#print axioms CryptoLogic.Examples.cut_emitted
#print axioms CryptoLogic.Examples.cut_halts
#print axioms CryptoLogic.Examples.nested_witnesses
#print axioms CryptoLogic.Examples.registered_composite
#print axioms CryptoLogic.General.Tree.sound
#print axioms CryptoLogic.General.Tree.extract_run
#print axioms CryptoLogic.General.Tree.runWitnesses_emitted
#print axioms CryptoLogic.General.Tree.normalize_paths
#print axioms CryptoLogic.General.Tree.normalize_witnesses
#print axioms Crypto.Plan.normalizePaths_idempotent
#print axioms Crypto.Plan.runNormalized_eq
#print axioms Crypto.Plan.runNormalized_substitute
#print axioms Crypto.Proof.runNormalized_eq
#print axioms Crypto.Model.extract_emitted
#print axioms Crypto.Model.runWitnesses_emitted
#print axioms Crypto.Model.normalized_emitted
#print axioms CryptoLogic.General.Examples.mixed_programs
#print axioms CryptoLogic.General.Examples.mixed_run
#print axioms CryptoLogic.General.Examples.substituted_run
#print axioms CryptoLogic.General.Examples.oracle_run
#print axioms CryptoLogic.General.Examples.mixed_sound
#print axioms CryptoLogic.General.Examples.mixed_extract
#print axioms CryptoLogic.General.ResourceExamples.mixed_witnesses
#print axioms CryptoLogic.General.ResourceExamples.mixed_emitted
#print axioms CryptoLogic.General.ResourceExamples.substituted_witnesses
#print axioms CryptoLogic.General.ResourceExamples.substituted_loss
#print axioms CryptoLogic.General.ResourceExamples.oracle_witnesses
#print axioms CryptoLogic.General.ResourceExamples.oracle_emitted
#print axioms Crypto.treeEquiv_cut
#print axioms Crypto.treeEquiv_plan
#print axioms Crypto.treeEquiv_loss
#print axioms Crypto.treeEquiv_witnesses
#print axioms Crypto.proof_iff
#print axioms Crypto.programs_run
#print axioms Crypto.Model.map_bounded
#print axioms Crypto.Model.map_secure
#print axioms CryptoLogic.MultiExamples.emit_comp
#print axioms CryptoLogic.MultiExamples.emit_proof
#print axioms CryptoLogic.MultiExamples.hybrid_run
#print axioms CryptoLogic.MultiExamples.replaced_run
#print axioms CryptoLogic.MultiExamples.repeated_run
#print axioms CryptoLogic.MultiExamples.hybrid_secure
#print axioms CryptoLogic.MultiExamples.hybrid_resources
#print axioms CryptoLogic.MultiExamples.shared_resources
#print axioms CryptoLogic.MultiExamples.hybrid_bounded
#print axioms CryptoLogic.MultiExamples.hybrid_extract
#print axioms CryptoLogic.MultiExamples.repeated_loss
#print axioms CryptoLogic.MultiExamples.leaf_halts
#print axioms CryptoLogic.MultiExamples.leaf_realizes
#print axioms CryptoLogic.MultiExamples.two_step_hybrid
#print axioms CryptoLogic.MultiExamples.resource_bounded_iff
#print axioms CryptoLogic.MultiExamples.larger_profile
#print axioms CryptoLogic.MultiExamples.too_short
#print axioms CryptoLogic.MultiExamples.Pipeline.cut
#print axioms CryptoLogic.MultiExamples.Pipeline.run
#print axioms CryptoLogic.MultiExamples.Pipeline.emitted_witnesses
#print axioms CryptoLogic.MultiExamples.Pipeline.compiled_halts
#print axioms CryptoLogic.MultiExamples.Pipeline.bounded
#print axioms CryptoLogic.MultiExamples.Pipeline.secure
#print axioms CryptoLogic.MultiExamples.affine_bound
#print axioms CryptoLogic.General.Condition.refinements
#print axioms CryptoLogic.General.Condition.forget
#print axioms CryptoLogic.General.Condition.refine_square
#print axioms CryptoLogic.General.ExecutionObject.emitted
#print axioms CryptoLogic.General.CertifiedReduction.arrow_run
#print axioms CryptoLogic.General.CertifiedObject.observe
#print axioms CryptoLogic.General.QuantitativeReduction.arrow_eq_iff
#print axioms Foundation.Probability.Stoch.measurable
#print axioms Foundation.Probability.Stoch.homEquiv
#print axioms Foundation.Probability.Stoch.measure_test
#print axioms Foundation.Probability.Stoch.lintegral_map
#print axioms Foundation.Probability.Stoch.swapIso
#print axioms Foundation.Probability.Stoch.swapIso_apply
#print axioms Foundation.Probability.Stoch.markov
#print axioms Foundation.Probability.Stoch.comp_congr_of_support
#print axioms Foundation.Probability.Stoch.copy_comp_apply
#print axioms Foundation.Probability.Stoch.copy_comp_eq_iff
#print axioms Foundation.Probability.Kernel.seq_congr_of_support
#print axioms Foundation.Probability.Kernel.joint
#print axioms Foundation.Probability.Kernel.joint_apply
#print axioms Foundation.Probability.Kernel.joint_eq_iff
#print axioms Foundation.Probability.probabilityGap.comm
#print axioms Foundation.Probability.probabilityGap.eq_zero_iff
#print axioms Foundation.Probability.probabilityGap.triangle
#print axioms Foundation.Probability.bind_congr_of_support
#print axioms Foundation.Probability.map_congr_of_support
#print axioms Foundation.Probability.eventProb_false
#print axioms Foundation.Probability.eventProb_pure
#print axioms Foundation.Examples.Categorical.flip_changes_joint
#print axioms Foundation.Probability.Stoch.deterministic_iff
#print axioms Foundation.Probability.Stoch.kleisliCatEquivalence
#print axioms Foundation.Probability.Stoch.kleisliEquivalence
#print axioms Foundation.Probability.Stoch.expectations
#print axioms Foundation.Probability.Stoch.support
#print axioms Foundation.Probability.Kernel.sure_iff_test
#print axioms Foundation.Probability.Kernel.possible_iff_test
#print axioms Foundation.Probability.RelLift.iff_joint
#print axioms Foundation.Probability.RelLift.bind
#print axioms Foundation.Probability.InputIndependent.withReference
#print axioms Foundation.Symmetric.OneTimePad.perfect_secrecy
#print axioms Foundation.Symmetric.OneTimePad.Native.perfect_secrecy
#print axioms Foundation.Probability.ObserverSpace.contraction
#print axioms Foundation.Probability.ObserverSpace.unrestricted_distance
#print axioms Foundation.Probability.GeneralKernelVariation.all_observers_iff
#print axioms Foundation.Probability.TimedExecution.Procedure.seq_bound
#print axioms CryptoOracle.Interface.semantics
#print axioms CryptoOracle.Interface.Within.expand

#print axioms CryptoLogic.Polygraph.Experiment.GameCoherence.Path.quotientEquiv
#print axioms CryptoLogic.Polygraph.Experiment.GameCoherence.edist_zero_iff
#print axioms CryptoLogic.Polygraph.Experiment.GameCoherence.approx_iff_observers
#print axioms CryptoLogic.Polygraph.Experiment.GameCoherence.edist_tensor
#print axioms CryptoLogic.Polygraph.Experiment.GameCoherence.kernelsBraided
#print axioms CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.Framed.edist_observe
#print axioms CryptoLogic.Polygraph.Experiment.ComputationalPath.quotientEquiv
#print axioms CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements.Action.functor
#print axioms CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements.Quantitative.evaluateCell
#print axioms CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements.Computational.evaluateCell
#print axioms Foundation.Examples.Categorical.fresh_bit
#print axioms Foundation.Examples.Categorical.shared_ne_independent
#print axioms Foundation.Examples.Categorical.pad_reference
#print axioms Foundation.Examples.Categorical.NullInput.approximate
#print axioms Foundation.Examples.Categorical.NullInput.no_exact
#print axioms Foundation.Examples.Categorical.charge_twice
#print axioms CryptoLogic.Polygraph.Experiment.GeneralInfiniteCorrelatedRecovery.native_observer_bound
#print axioms CryptoLogic.Polygraph.Experiment.GeneralInfiniteCorrelatedRecovery.native_frame_distance

#print axioms Foundation.Logic.SharedInference.Certificate.unique_derivation
#print axioms Foundation.Logic.SharedInference.compile_closed_correct
#print axioms Foundation.Logic.SharedInference.compileChecked_closed
#print axioms Foundation.Logic.SharedInference.Accepted.eval_arrow
#print axioms Foundation.Logic.SharedInference.Accepted.quotientEquiv
#print axioms Foundation.Logic.SharedInference.Accepted.action_eq_iff
#print axioms Foundation.Logic.SharedInference.Accepted.compile_cut
#print axioms Foundation.Logic.SharedInference.Repeated.different_sizes
#print axioms Foundation.Logic.SharedInference.Repeated.producers

#print axioms Foundation.Probability.Kernel.conditional_mass
#print axioms Foundation.Probability.Kernel.bind_conditional
#print axioms Foundation.Probability.Coupling.transport
#print axioms Foundation.Probability.Coupling.independent
#print axioms Foundation.Probability.Coupling.diagonal
#print axioms Foundation.Probability.Coupling.bind
#print axioms Foundation.Probability.Coupling.gap
#print axioms Foundation.Probability.Coupling.ofMapEq
#print axioms Foundation.Probability.Coupling.ofMapEq_agrees
#print axioms Foundation.Probability.RelLift.map_eq_iff
#print axioms Foundation.Probability.RelLift.comp
#print axioms Foundation.Probability.RelLift.factor
#print axioms Foundation.Probability.RelLift.comp_iff
#print axioms Foundation.Probability.RelationObject.leftKernel
#print axioms Foundation.Probability.RelationObject.rightKernel
#print axioms Foundation.Probability.RelLift.functor
#print axioms Foundation.Probability.RelLift.map_graph
#print axioms Foundation.Probability.RelLift.pure_iff

#print axioms Foundation.Probability.TimedBudget.forget
#print axioms Foundation.Probability.TimedBudget.cost
#print axioms Foundation.Probability.TimedBudget.eq_iff
#print axioms Foundation.Probability.TimedBudget.weaken_comp
#print axioms Foundation.Probability.TimedBudget.tight_iff
#print axioms Foundation.Probability.TimedBudget.tight_comp_le
#print axioms Foundation.Probability.TimedBudget.strict_composition

#print axioms Foundation.Probability.TimedExecution.Procedure.budgeted_semantics
#print axioms Foundation.Probability.TimedExecution.Procedure.budgeted_run
#print axioms Foundation.Probability.TimedExecution.Procedure.budgeted_seq
#print axioms Foundation.Probability.TimedExecution.Procedure.budgeted_seq_project
