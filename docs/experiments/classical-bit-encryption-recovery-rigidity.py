"""Audit full-grid exact-recovery obstruction on a concrete five-state edge.

Equal finite cardinality forces recoverable stochastic kernels to be
permutations. The actual cipher edge has unequal atom-mass multisets. The
obstruction covers arbitrary ambient state kernels and arbitrary game paths,
without assuming a selected coupling or a time bound. It does not rule out
noninvertible coherence, approximate recovery, or refined retained states.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Logic.Polygraph.RecoveryRigidity'
DECLARATIONS = [
    'Foundation.Probability.KernelRecovery.equal_card_separated_pure',
    'Foundation.Probability.KernelRecovery.equal_card_recovery_pure',
    'Foundation.Probability.KernelRecovery.equal_card_preserving_recovery',
    'Foundation.Probability.KernelRecovery.equal_card_preserving_atom',
    'Foundation.Probability.RecoveryViewTransport.forward',
    'Foundation.Probability.RecoveryViewTransport.reverse',
    'Foundation.Probability.RecoveryViewTransport.used_target_in_view',
    'Foundation.Probability.RecoveryViewTransport.induced_preserves',
    'Foundation.Probability.RecoveryViewTransport.induced_recovers',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.chain',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.source',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.target',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.chain_valid',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.edge',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.source_counts',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.target_counts',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.keyLaw',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.key_atom',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.source_full',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.target_full',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.unmatched_atom',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.no_exact_recoverable_transport',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.not_every_edge_exactly_recoverable',
    'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.RecoveryRigidity.joint_law_factor',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.stateView',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.readState',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.state_view_inverse',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.native_endpoint_law',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.no_full_state_exact_recovery',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.sourceGame',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.targetGame',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.no_path_recovery',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.no_identity_cell',
    'CryptoLogic.Polygraph.Experiment.RecoveryRigidity.no_stationary_cell',
]
THEOREM_COUNT = 24
DEFINITION_COUNT = 10

def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_declaration': axioms,
        'sorry_or_additional_axioms_in_listed_declarations': False,
        'audited_theorem_count': THEOREM_COUNT,
        'audited_definition_count': DEFINITION_COUNT,
        'equal_cardinality_separated_kernels_are_pure_permutations': True,
        'equal_cardinality_preserving_recovery_preserves_atom_masses_up_to_permutation': True,
        'ambient_state_recovery_transports_to_faithful_finite_views': True,
        'grid_source_vertex': [1, 2, 3],
        'grid_target_vertex': [1, 2, 4],
        'actual_grid_edge_verified': True,
        'source_absolute_atom_counts': [43, 43, 42, 111, 17],
        'target_absolute_atom_counts': [45, 44, 39, 111, 17],
        'denominator': 256,
        'both_five_state_supports_full': True,
        'no_preserving_exactly_recoverable_transport_for_any_coupling': True,
        'no_arbitrary_full_cell_state_kernel_pair_with_exact_recovery': True,
        'native_930_step_endpoint_full_cell_laws_connected': True,
        'arbitrary_source_and_target_terminal_control_views_supported': True,
        'no_roundtrip_identity_four_cell_for_any_intervening_game_paths': True,
        'no_identity_kernel_stationary_cell_regardless_of_loss_budget': True,
        'all_grid_edges_exactly_recoverable_family_ruled_out': True,
        'general_noninvertible_coherence_ruled_out': False,
        'approximate_recovery_ruled_out': False,
        'additional_retained_state_ruled_out': False,
        'previous_two_to_five_state_native_recovery_invalidated': False,
        'novelty_and_necessity_assessment_owner': 'user',
        'source_sha256': sources,
    }, indent=2))

if __name__ == '__main__':
    main()
