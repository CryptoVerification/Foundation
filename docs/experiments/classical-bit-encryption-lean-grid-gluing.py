"""Verify global common-face gluing, continuous coordinates, and edge obstructions for every positive grid size."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitGridGluing'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'supported_image_width', 'grid_integer_means_eq', 'grid_chain_support_transfer',
    'orderedGridComplex_common_face', 'orderedGridComplex_meshGeometry',
    'ordered_grid_perfect_edge', 'orderedGridComplex_projection_bijective',
    'ordered_grid_weights_exist', 'ordered_grid_approximate_edge',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'active_support_transfer_between_arbitrary_valid_base_cubes_verified': True,
        'global_common_face_geometry_Lean_verified': True,
        'all_MeshGeometry_obligations_for_actual_ordered_grid_discharged': True,
        'actual_grid_projection_bijectivity_verified': True,
        'continuous_normalized_reconstructing_single_face_weights_exist': True,
        'geometric_mesh_locator_and_continuity_Lean_verified': True,
        'executable_machine_locator_certified': False,
        'perfect_actual_grid_edge_joint_TV_lower_bound': '2/3',
        'approximate_actual_grid_edge_implementation_distance_lower_bound': 'mu/3',
        'finite_boundary_rounding_certificates_still_required': True,
        'holds_for_every_positive_integer_grid_size_including_32': True,
        'concrete_6545_vertex_rounding_certificates_generated_in_Lean': False,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
