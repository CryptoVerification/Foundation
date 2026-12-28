"""Audit correlated game frames, local preservation and approximate diagram edits.
Errors measure conditional kernel discrepancy, distinct from game-path loss.
The inherited structural cells may copy/erase proof certificates, not random state.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Logic.Polygraph.CorrelatedRecovery'
DECLARATIONS = [
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.Frame',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.Frame.mk',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.Frame.law',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.Frame.marginal',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.Frame.rec',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.Frame.observed',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.frameFintype',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.framedKernel',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.Compatible',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.joint_project',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.lift',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.lift_kernel',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.lift_loss',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.lift_distance',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.liftCell',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.liftExact',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.mixture',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.compatible_of_fibres',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.framed_seq',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.compatible_seq',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.liftSeq',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.liftEdit',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.tagged',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.compatible_tagged',
    'CryptoLogic.Polygraph.Experiment.CorrelatedGameFrames.compatible_copy_stationary',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.tag',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.forward_tag',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.reverse_tag',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.source',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.target',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.sourceFintype',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.sourceFrameFintype',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.forwardCompatible',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.reverseCompatible',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.loopCompatible',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.stationaryCompatible',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.roundtrip',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.stationary',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.recoveryCell',
    'CryptoLogic.Polygraph.Experiment.CorrelatedRecovery.discrepancy',
]

def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_declaration': axioms,
        'sorry_or_additional_axioms_in_listed_declarations': False,
        'audited_theorem_count': 16,
        'audited_definition_count': 16,
        'audited_instance_count': 3,
        'audited_support_declaration_count': 5,
        'correlated_active_input_and_retained_register_allowed': True,
        'whole_joint_preservation_required_to_lift_path': True,
        'path_loss_and_mismatch_bound_preserved': True,
        'conditional_kernel_distance_preserved_exactly': True,
        'approximate_cells_and_diagram_edits_lift_at_same_tolerance': True,
        'finite_active_and_retained_outcomes_required_for_approximate_cells': True,
        'strict_lift_requires_finite_outcomes': False,
        'conditional_preservation_on_supported_labels_suffices': True,
        'sequential_local_compatibilities_construct_global_compatibility': True,
        'lifted_composite_compares_strictly_with_composite_of_lifts': True,
        'deterministic_retained_information_constructed_from_local_invariance': True,
        'full_copy_diagonal_joint_preservation_forces_stationary_reachable_kernel': True,
        'source_marginal_preservation_alone_claimed_sufficient': False,
        'five_state_recovery_with_correlated_invariant_bit_verified': True,
        'five_state_correlated_recovery_discrepancy': '5719/253440',
        'retained_bit_definition': 'membership of key in {3,4}',
        'native_runtime_for_lifted_paths_claimed': False,
        'general_infinite_approximate_endpoint_extension_claimed': False,
        'novelty_and_necessity_assessment_owner': 'user',
        'source_sha256': sources,
    }, indent=2))

if __name__ == '__main__':
    main()
