"""Build and audit the exact eight-fair-bit realization of the table key law.

This semantic result does not assert a Foundation machine runtime bound.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitEightBitSampler'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'sampleCounts_fiber_card', 'sampleCounts_event_probability',
    'sampleCounts_bits_event_probability', 'tableNaturalCounts_sum',
    'tableSampleEightBits_probability', 'tableSampleEightBits_cipher_weight',
]


def main():
    axioms, sources = verify(
        __file__, MODULE, DECLARATIONS, NAMESPACE,
        prerequisites=(
            'classical-bit-encryption-lean-eight-bit-boundary.py',
        ),
    )
    print(json.dumps({
        'target_module': MODULE,
        'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'grid_vertex_settings': 6545,
        'independent_uniform_bits': 8,
        'key_labels': 5,
        'all_vertex_key_weights_realized_exactly': True,
        'decoder_is_computable_Lean_definition': True,
        'key_law_is_the_existing_tableFiveCipher_key_law': True,
        'Foundation_machine_execution_certified': False,
        'Foundation_machine_runtime_bound_certified': False,
        'all_edge_upper_bound_verified_by_this_record': False,
        'unrestricted_cryptographic_security_separation': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
