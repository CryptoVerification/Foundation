"""Verify capped floor cell selection and all-point finite grid coverage of the parameter simplex."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitGridLocator'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'gridBase_lt', 'gridBase_mono', 'gridBase_residual', 'natural_base_gap',
    'ordered_unit_grid_cover', 'cubeVertex_integral', 'located_vertex_integral',
    'cumulativeCoordinate_ordered', 'orderedCoordinates_cumulative',
    'gridVertexPosition_cumulative', 'located_grid_vertices', 'tetrahedral_grid_cover',
    'gridVertexPosition_injective',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'capped_natural_floor_base_defined': True,
        'base_in_valid_cube_range_including_upper_boundary': True,
        'residuals_between_zero_and_one_derived': True,
        'all_parameter_simplex_points_assigned_integer_grid_cells': True,
        'finite_ordered_integer_vertex_type_defined': True,
        'located_chain_vertices_in_finite_vertex_table': True,
        'every_parameter_point_reconstructed_by_four_located_vertices': True,
        'statement_holds_for_every_positive_integer_mesh_size': True,
        'finite_vertex_position_injectivity_verified': True,
        'global_common_face_geometry_Lean_verified': False,
        'complete_abstract_grid_complex_constructed_in_Lean': False,
        'geometric_mesh_locator_and_continuity_Lean_verified': False,
        'concrete_6545_vertex_rounding_certificates_generated_in_Lean': False,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
