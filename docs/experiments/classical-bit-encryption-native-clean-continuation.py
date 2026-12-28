"""Audit native erasure, full configuration factorization, and continuing callers.

This checks physical history erasure and a concrete ciphertext-toggle caller.
No novelty or polynomial compiler-size claim is made.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Machine.Native.CleanCipherContinuation'
DECLARATIONS = [
    'Machine.NativePrivateHistoryErasure.atom_run',
    'Machine.NativePrivateHistoryErasure.atom_stops',
    'Machine.NativePrivateHistoryErasure.code_length', 'Machine.NativePrivateHistoryErasure.stops',
    'Machine.NativePrivateHistoryErasure.run', 'Machine.NativePrivateHistoryErasure.apply_append',
    'Machine.NativePrivateHistoryErasure.erase_length',
    'Machine.NativePrivateHistoryErasure.protected_length',
    'Machine.NativePrivateHistoryErasure.erase_cells',
    'Machine.NativePrivateHistoryErasure.protected_cells',
    'Machine.NativePrivateHistoryErasure.cleanup_stops',
    'Machine.NativePrivateHistoryErasure.cleanup_length',
    'Machine.NativeCleanEightBitCipher.finish_resume',
    'Machine.NativeCleanEightBitCipher.source_run', 'Machine.NativeCleanEightBitCipher.cleanup_run',
    'Machine.NativeCleanEightBitCipher.run', 'Machine.NativeCleanEightBitCipher.stops',
    'Machine.NativeCleanEightBitCipher.observe_finish',
    'Machine.NativeCleanEightBitCipher.observed_run',
    'Machine.NativeCleanEightBitCipher.initial_law',
    'Machine.NativeCleanEightBitCipher.haltsWithin',
    'Machine.NativeCleanEightBitCipher.polynomial_time', 'Machine.NativeCiphertextToggle.run',
    'Machine.NativeCiphertextToggle.stops', 'Machine.NativeSequenceResultLaw.run',
    'Machine.NativeCleanCipherContinuation.run', 'Machine.NativeCleanCipherContinuation.stops',
    'Machine.NativeCleanCipherContinuation.initial_observation',
    'Machine.NativeCleanCipherContinuation.observer_bound',
    'Machine.NativeCleanCipherContinuation.toggle_stops',
    'Machine.NativeCleanCipherContinuation.toggle_run',
    'Machine.NativeCleanCipherContinuation.toggle_initial_law',
    'Machine.NativeCleanCipherContinuation.toggle_haltsWithin',
    'Machine.NativeCleanCipherContinuation.toggle_polynomial_time',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'physical_history_erasure_verified': True,
        'protected_nearest_key_cell_count': 3,
        'erased_request_cell_count': 19,
        'erased_coin_cell_count': 8,
        'cleanup_code_length': 436,
        'cleanup_runtime_bound': 262,
        'cipher_and_cleanup_runtime_bound': 411,
        'full_formatted_configuration_law_factors_through_key_ciphertext': True,
        'raw_initial_observation_law_verified': True,
        'arbitrary_continuation_contract': 'caller stops on every physical input/output tape within T transitions',
        'cipher_cleanup_caller_runtime_bound': '411+T+1',
        'continuation_receives_real_returned_tapes': True,
        'observer_bound_transport_requires_explicit_source_bound_and_admission': True,
        'numerical_37_over_128_observer_bound_discharged_here': False,
        'concrete_caller': 'read preceding ciphertext, replace with its complement, return head',
        'concrete_caller_stops_all_tapes_in': 6,
        'concrete_caller_combined_runtime_bound': 418,
        'private_key_retained': True,
        'key_hidden_security_advantage_claimed': False,
        'polynomial_compiler_size_claimed': False,
        'newness_established': False,
        'infinity_categories_shown_necessary': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
