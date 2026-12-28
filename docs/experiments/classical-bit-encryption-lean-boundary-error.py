"""Replay the local-to-global normalized boundary error certificate in Lean."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitBoundaryError'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'mass_difference_le', 'normalized_signed_distance_mul', 'coordinate_half_distance',
    'normalized_coordinate_error_mul', 'eight_bit_coordinate_error', 'weighted_error_l1_le',
    'weighted_bias_zero', 'sharpAffine_boundary_mass_lower', 'boundaryScaleSum_bounds',
    'affine_boundary_average', 'projective_eight_bit_boundary_error',
    'local_rounding_coordinate_error', 'locally_rounded_boundary_forces_zero',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'local_l1_rounding_error_premise': '1/64',
        'derived_normalized_boundary_coordinate_error': '3/64',
        'within_robust_Brouwer_tolerance': '3/64 < 1/18',
        'projective_denominator_bounds_derived': ['1/3', '1'],
        'ideal_mixture_affine_reconstruction_derived': True,
        'finite_local_witness_to_boundary_error_to_Brouwer_zero_checked': True,
        'geometric_mesh_locator_and_continuity_Lean_verified': False,
        'concrete_6545_vertex_rounding_certificates_generated_in_Lean': False,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
