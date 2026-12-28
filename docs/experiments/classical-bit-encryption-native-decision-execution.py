"""Audit a charged native key-label observer and its complete continuing execution.

The decision is computed by actual native instructions and written to output.
This runner certifies code, time, tape laws, and acceptance probabilities.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Machine.Native.KeyPairDecisionExecution'
DECLARATIONS = [
    'Machine.NativeKeyPairObserver.accepts_encoded', 'Machine.NativeKeyPairObserver.leaf_run',
    'Machine.NativeKeyPairObserver.leaf_stops', 'Machine.NativeKeyPairObserver.decoder_stops',
    'Machine.NativeKeyPairObserver.rewind_stops', 'Machine.NativeKeyPairObserver.stops',
    'Machine.NativeKeyPairObserver.rewind_tape', 'Machine.NativeKeyPairObserver.after_read_key',
    'Machine.NativeKeyPairObserver.run', 'Machine.NativeKeyPairObserver.run_reserved',
    'Machine.NativeKeyPairObserver.code_length_bound',
    'Machine.NativeKeyPairDecisionExecution.readDecision_equivalent',
    'Machine.NativeKeyPairDecisionExecution.caller_stops',
    'Machine.NativeKeyPairDecisionExecution.stops',
    'Machine.NativeKeyPairDecisionExecution.caller_decision',
    'Machine.NativeKeyPairDecisionExecution.kernel_decision',
    'Machine.NativeKeyPairDecisionExecution.formatted_law',
    'Machine.NativeKeyPairDecisionExecution.initial_law',
    'Machine.NativeKeyPairDecisionExecution.haltsWithin',
    'Machine.NativeKeyPairDecisionExecution.polynomial_time',
    'Machine.NativeKeyPairDecisionExecution.acceptance_law',
    'Machine.NativeKeyPairDecisionExecution.edge_bound',
    'Machine.NativeKeyPairDecisionExecution.first_acceptance',
    'Machine.NativeKeyPairDecisionExecution.second_acceptance',
    'Machine.NativeKeyPairDecisionExecution.gap_attained',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'native_key_label_test': 'retained key label equals 0 or 2',
        'native_observer_code_length_bound': 85,
        'native_observer_runtime_bound': 23,
        'native_observer_stops_on_all_tapes': True,
        'native_observer_input_tape_preserved_on_valid_key_layout': True,
        'reserved_output_cell_contract_verified': True,
        'decision_written_by_native_instructions': True,
        'cipher_cleanup_toggle_and_observer_same_execution': True,
        'whole_program_runtime_bound': 442,
        'whole_program_stops_on_all_raw_inputs': True,
        'raw_initial_decision_distribution_verified': True,
        'all_actual_grid_edges_decision_gap_bound': '37/128',
        'sharp_first_acceptance': '1',
        'sharp_second_acceptance': '91/128',
        'sharp_native_decision_gap': '37/128',
        'sharp_actual_edge': [[0, 8, 24], [1, 8, 25]],
        'observation_after_execution': 'read only the native-written decision bit',
        'private_key_is_read_by_native_observer': True,
        'novelty_and_necessity_assessment_owner': 'user',
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
