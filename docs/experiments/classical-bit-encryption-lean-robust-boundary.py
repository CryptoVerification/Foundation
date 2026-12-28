"""Replay the robust 1/18 boundary obstruction and its edge consequences."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRobustBoundary'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'sharpAffine_mass_le_one', 'robust_sharp_extension_forces_zero',
    'robust_sharp_parameterized_perfect_edge', 'robust_sharp_parameterized_approximate_edge',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'allowed_boundary_normalized_coordinate_error': '1/18',
        'perfect_internal_edge_lower_bound': '2/3',
        'approximate_internal_edge_lower_bound': 'margin/3',
        'boundary_nonnullity_is_a_premise': False,
        'exact_boundary_equality_required': False,
        'tolerance_proved_optimal': False,
        'finite_mesh_locator_or_projective_rounding_estimate_Lean_verified': False,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
