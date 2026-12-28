"""Replay the conditional nonnull-boundary to large-edge Lean theorem."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitBoundaryCertificate'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'mass_pos_of_ne_zero', 'normalizeSigned_bias', 'normalizeSigned_mass', 'normalizeSigned_fixed',
    'nonnull_boundary_forces_zero', 'nonnull_boundary_forces_perfect_edge',
    'nonnull_boundary_forces_approximate_edge',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'boundary_nonnullity_is_explicit_premise': True,
        'contractible_interior_is_explicit_premise': True,
        'continuous_zero_sum_interpolant_is_explicit_premise': True,
        'single_cell_convex_cover_is_explicit_premise': True,
        'conditional_boundary_to_zero_and_actual_edge_derived': True,
        'four_points_or_barycentric_coefficients_required_from_user': False,
        'perfect_joint_TV_edge_lower_bound': '2/3',
        'approximate_internal_TV_edge_lower_bound': 'margin/3',
        'concrete_boundary_nonnullity_checked': False,
        'concrete_simplicial_interpolant_and_cover_constructed': False,
        'Foundation_bounded_machine_realization_checked': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
