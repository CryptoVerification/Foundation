"""Verify automatic boundary support and global finite projective interpolation in Lean."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitProjectiveInterpolation'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'active_vertex_on_boundary', 'projectiveMixture_boundary_error', 'projectiveDenominator_lower',
    'projectiveInterpolation_forces_zero',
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
        'active_boundary_support_derived_from_barycentric_reconstruction': True,
        'boundary_error_derived_from_finite_vertex_rounding': True,
        'pointwise_boundary_witness_required': False,
        'continuous_interpolant_derived_from_continuous_weights': True,
        'projective_denominator_lower_bound': '1/3',
        'Brouwer_zero_for_interpolant_checked': True,
        'geometric_mesh_locator_and_continuity_Lean_verified': False,
        'concrete_6545_vertex_rounding_certificates_generated_in_Lean': False,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
