"""Build and audit an actual edge attaining joint distance 37/128.

The all-edge upper bound is deliberately outside this certificate's scope.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitEightBitSharpWitness'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'sharpTableChain_valid', 'sharpTableChain_edge', 'sharpTableChain_count_distance',
    'sharpTableChain_jointTV',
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
        'edge_endpoints_in_ordered_coordinates': [[0, 8, 24], [1, 8, 25]],
        'actual_grid_edge_verified': True,
        'integer_count_distance': 148,
        'joint_TV_for_each_message': '37/128',
        'distance_retains_secret_key_label': True,
        'all_edge_upper_bound_verified_by_this_record': False,
        'unrestricted_cryptographic_security_separation': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
