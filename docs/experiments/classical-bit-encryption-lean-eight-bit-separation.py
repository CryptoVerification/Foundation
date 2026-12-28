# Emit a certificate only after the complete target and its axiom audits pass.
"""Verify the complete concrete four-versus-five key separation, including every actual grid edge."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitEightBitSeparation'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'EightBitTable.neighbors_checked', 'cubeVertex_monotone_step', 'gridChain_nat_difference',
    'neighbor_mask_exists', 'table_chain_oriented_distance', 'table_chain_distance',
    'table_five_key_edge_upper', 'table_five_key_implementation_upper', 'table_perfect_separation',
    'table_approximate_separation',
]


def main():
    axioms, sources = verify(
        __file__, MODULE, DECLARATIONS, NAMESPACE,
        extra=(
            'classical-bit-encryption-lean-eight-bit-neighbor-slices.py',
            'classical-bit-encryption-lean-eight-bit-data.py',
            'classical-bit-encryption-mesh-separation.py',
        ),
    )
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'grid_size': 32,
        'vertex_settings_in_generated_table': 6545,
        'kernel_checked_vertex_rows': 33,
        'kernel_checked_binary_neighbor_rows': 33,
        'axiom_audit_covers_neighbor_rows_via_aggregate_theorem': True,
        'no_native_reduction_axiom_used': True,
        'all_actual_grid_edges_covered_by_binary_neighbor_certificates': True,
        'five_key_integer_count_difference_upper_bound': 148,
        'five_key_actual_grid_edge_joint_TV_upper_bound': '37/128',
        'actual_fixed_boundary_four_key_required_edge_lower_bound': '2/3',
        'actual_fixed_boundary_approximate_four_key_required_edge_lower_bound': '7/24',
        'approximate_four_key_privacy_plus_twice_correctness_budget': '1/8',
        'certified_approximate_strict_gap': '1/384',
        'four_key_boundary_preserving_family_proven_nonempty': True,
        'first_four_boundary_keys_match_and_fifth_is_zero': True,
        'complete_finite_comparison_in_single_Lean_theorems': True,
        'unrestricted_cryptographic_security_separation': False,
        'concrete_6545_vertex_rounding_certificates_generated_in_Lean': True,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
