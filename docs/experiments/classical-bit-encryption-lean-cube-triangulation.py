"""Verify the concrete six-tetrahedron cube cover and its ordered-coordinate tie rule."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitCubeTriangulation'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'cube_order_exists', 'cubeWeights_sum', 'cubeWeights_nonneg', 'cube_chain_coordinate',
    'cubeWeights_reconstruct', 'cube_chain_cover', 'cubeWeights_recover',
    'cube_chain_affineIndependent', 'grid_cube_chain_cover', 'cube_stable_order_exists',
    'cube_stable_sorted', 'cube_stable_chain_ordered', 'cubeVertex_bounds',
    'ordered_grid_cube_cover',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'six_cube_chain_tetrahedra_defined': True,
        'all_real_cube_points_covered_in_Lean': True,
        'nonnegative_normalized_reconstructing_coefficients_derived': True,
        'each_cube_chain_affine_independent': True,
        'arbitrary_positive_scale_and_translation_cover_checked': True,
        'decreasing_axis_tie_rule_verified': True,
        'ordered_chamber_chain_preservation_verified': True,
        'ordered_grid_cube_cover_for_all_real_points_verified': True,
        'all_parameter_simplex_points_assigned_integer_grid_cells': False,
        'global_common_face_geometry_Lean_verified': False,
        'geometric_mesh_locator_and_continuity_Lean_verified': False,
        'concrete_6545_vertex_rounding_certificates_generated_in_Lean': False,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
