import Foundation.Logic.SharedCategory
import Foundation.Crypto.Semantics.Probability.RelationalComposition
import Foundation.Crypto.Semantics.TimedBudgetCategory
import Foundation.Examples.CryptoNormalForm
import Foundation.Crypto.Meta.NormalForm
import Foundation.Crypto.Logic.Presented.Representation
import Foundation.Crypto.Meta.General.RefinementCategory
import Foundation.Probability.Measurable
import Foundation.Examples.Categorical
import Foundation.Examples.CategoricalFrames
import Foundation.Constructions.Symmetric.OneTimePadNative
import Foundation.Crypto.Logic.Presented.Category
import Foundation.Crypto.Logic.Polygraph.ComputationalCategory
import Foundation.Crypto.Logic.Polygraph.GameProofComputational
import Foundation.Crypto.Logic.Polygraph.GameProofQuantitative
import Foundation.Crypto.Meta.General.CertifiedPipeline

-- Run with `lake env lean docs/categorical-axioms.lean` after `lake build`.
-- Inspect the transitive axiom dependencies of the constructions and examples.

#print axioms Foundation.Logic.Pred.existentialAdjunction
#print axioms Foundation.Logic.Pred.universalAdjunction
#print axioms Foundation.Logic.Pred.beckChevalley
#print axioms Foundation.Logic.Pred.frobenius
#print axioms Foundation.Logic.Context.finiteProducts
#print axioms Foundation.Logic.Context.tensor_eq_pair
#print axioms Foundation.Logic.Model.preservesFiniteProducts
#print axioms Foundation.Logic.Translation.preservesFiniteProducts
#print axioms Foundation.Logic.Derivation.denote_substitute
#print axioms Foundation.Logic.Model.homEquiv
#print axioms Foundation.Logic.Model.liftedIso
#print axioms Foundation.Logic.Model.productEquivalence
#print axioms Foundation.Logic.ProductModels.reconstruction
#print axioms Foundation.Logic.Context.representation
#print axioms Foundation.Logic.Context.recover_comp
#print axioms CryptoLogic.Presented.naturalEquiv
#print axioms CryptoLogic.Presented.natural_cut
#print axioms CryptoLogic.Presented.natural_plan
#print axioms CryptoLogic.Presented.natural_loss
#print axioms CryptoLogic.Presented.natural_witnesses
#print axioms CryptoLogic.Presented.derivable_iff_all_models
#print axioms CryptoLogic.Problem.secure_eq_forall
#print axioms CryptoLogic.Problem.secure_pull
#print axioms CryptoLogic.Problem.bounded_pull
#print axioms CryptoLogic.Registered.path_reify
#print axioms CryptoLogic.Registered.path_problem
#print axioms CryptoLogic.Registered.forgetBudget
#print axioms CryptoLogic.Registered.selected_family
#print axioms CryptoLogic.Registered.selected_program
#print axioms CryptoLogic.Registered.selected_budget
#print axioms CryptoLogic.Registered.selected_loss
#print axioms CryptoLogic.Registered.derivable_iff_path
#print axioms CryptoLogic.Examples.NormalForms.registered_composite
#print axioms CryptoLogic.Derivation.sound
#print axioms CryptoLogic.Derivation.sound_of_selected
#print axioms CryptoLogic.MultiTree.sound
#print axioms CryptoLogic.General.Tree.sound
#print axioms CryptoLogic.Presented.treeEquiv_cut
#print axioms CryptoLogic.Presented.treeEquiv_plan
#print axioms CryptoLogic.Presented.treeEquiv_loss
#print axioms CryptoLogic.Presented.treeEquiv_witnesses
#print axioms CryptoLogic.Presented.proof_iff
#print axioms CryptoLogic.Presented.programs_run
#print axioms CryptoLogic.Presented.Interpretation.map_bounded
#print axioms CryptoLogic.Presented.Interpretation.map_secure
#print axioms CryptoLogic.Presented.Legacy.unary_arrow
#print axioms CryptoLogic.Presented.Legacy.multi_arrow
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
#print axioms Foundation.Probability.Stoch.markov
#print axioms Foundation.Probability.Stoch.deterministic_iff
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
#print axioms Foundation.Probability.Coupling.ofMapEq
#print axioms Foundation.Probability.Coupling.ofMapEq_agrees
#print axioms Foundation.Probability.RelLift.map_eq_iff
#print axioms Foundation.Probability.RelLift.comp
#print axioms Foundation.Probability.RelLift.factor
#print axioms Foundation.Probability.RelLift.comp_iff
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
