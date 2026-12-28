"""Audit charged physical history erasure for the native repaired coupling.

The entry remains a two-bit raw request. A canonical reference exit adapter
and a full-reference-state request preparation program remain separate.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Logic.Polygraph.NativeCleanCoupling'
DECLARATIONS = [
    'Machine.NativeCleanRecoverableCoupling.cleanup',
    'Machine.NativeCleanRecoverableCoupling.cleanup_stops',
    'Machine.NativeCleanRecoverableCoupling.cleanup_length',
    'Machine.NativeCleanRecoverableCoupling.code', 'Machine.NativeCleanRecoverableCoupling.finish',
    'Machine.NativeCleanRecoverableCoupling.cleanup_run',
    'Machine.NativeCleanRecoverableCoupling.full_run',
    'Machine.NativeCleanRecoverableCoupling.observe_finish',
    'Machine.NativeCleanRecoverableCoupling.framed_law',
    'Machine.NativeCleanRecoverableCoupling.initial_law',
    'Machine.NativeCleanRecoverableCoupling.initial_state_law',
    'Machine.NativeCleanRecoverableCoupling.cleanup_coin_independent',
    'Machine.NativeCleanRecoverableCoupling.stops',
    'Machine.NativeCleanRecoverableCoupling.haltsWithin',
    'Machine.NativeCleanRecoverableCoupling.bounded',
    'Machine.NativeCleanRecoverableCoupling.polynomial_time',
    'Machine.NativeCleanRecoverableCoupling.code_length',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.nativeLaw',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.native_law',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.nativeProgram',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.native_realization',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.reification',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.contextPath',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.nativeResultLaw',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.native_result_law',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.native_result_target',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.output_finish',
    'CryptoLogic.Polygraph.Experiment.NativeCleanCoupling.public_packet',
]
THEOREM_COUNT = 19
DEFINITION_COUNT = 9

def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_declaration': axioms,
        'sorry_or_additional_axioms_in_listed_declarations': False,
        'audited_theorem_count': THEOREM_COUNT,
        'audited_definition_count': DEFINITION_COUNT,
        'request_bits': 2,
        'fair_coin_bits': 7,
        'erased_history_cells': 9,
        'preserved_private_key_cells': 3,
        'cleanup_runtime_bound_steps': 100,
        'cleanup_code_length': 166,
        'single_continuing_runtime_bound_steps': 212,
        'single_continuing_code_length_bound': 8255,
        'all_raw_inputs_stop_at_declared_budget': True,
        'full_framed_configuration_law_factors_through_sampled_key': True,
        'standard_initial_full_cell_state_law_verified': True,
        'same_key_cleanup_exits_equal_for_different_coin_words': True,
        'preserved_key_ciphertext_and_recovery_joint_law_verified': True,
        'standard_evalWithin_public_packet': 'pure (some [ciphertext, source bit])',
        'averaged_native_key_ciphertext_law_equals_target_experiment': True,
        'logical_distribution_reification_verified': True,
        'full_reference_state_to_request_adapter_verified': False,
        'canonical_reference_exit_adapter_verified': False,
        'novelty_and_necessity_assessment_owner': 'user',
        'source_sha256': sources,
    }, indent=2))

if __name__ == '__main__':
    main()
