"""Verify integer support transfer and width-one chain functionals for common-face geometry."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitIntegralChain'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'integral_support_le', 'integral_support_ge', 'cubeAxisOrder_bijective',
    'cubeVertex_order_coordinate', 'cubeVertex_sorted', 'cube_difference_one_sided',
    'cube_difference_width', 'cube_binary_member', 'integral_chain_region_member',
    'integral_average_le', 'integral_average_ge', 'gridIntegralCoordinate_injective',
    'gridChain_integral_coordinate', 'gridChain_coordinate_width', 'gridChain_difference_width',
    'gridChain_region_member',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'integer_width_one_average_to_active_support_inequalities_verified': True,
        'cube_coordinate_differences_have_width_one_verified': True,
        'binary_points_in_chain_order_region_are_chain_vertices_verified': True,
        'translated_integer_chain_region_membership_verified': True,
        'actual_grid_chain_integer_coordinate_width_verified': True,
        'actual_grid_chain_integer_difference_width_verified': True,
        'actual_table_vertex_region_to_chain_membership_verified': True,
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
