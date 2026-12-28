"""Verify integer dyadic cipher certificates and exact boundary rounding transport."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitDyadicCertificate'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'dyadic_l1_exact', 'dyadic_jointTV_exact', 'eight_bit_jointTV_le',
    'integer_rounding_coordinate_error', 'eight_bit_rounding_l1', 'normalizeSigned_div_pos',
    'gridVertexPosition_numerator', 'sharpAffine_grid_numerator', 'normalizeSigned_grid_numerator',
    'grid_boundary_integer_error',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'signed_integer_mass_and_bias_construct_perfect_cipher': True,
        'integer_l1_difference_equals_actual_joint_TV_times_2D': True,
        'eight_bit_integer_difference_148_implies_joint_TV_le_37_over_128': True,
        'integer_cross_products_imply_rounding_error_verified': True,
        'grid_affine_raw_integer_numerator_relation_verified': True,
        'integer_vertex_error_certificate_to_actual_normalized_boundary_verified': True,
        'concrete_table_values_checked_in_this_record': False,
        'concrete_6545_vertex_rounding_certificates_generated_in_Lean': False,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
