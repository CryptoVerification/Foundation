"""Verify local affine geometry implies global mesh coordinates and cryptographic edge bounds."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitMeshGeometry'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'sum_supported_on_face', 'face_weights_of_mem_convexHull', 'supported_weights_mem_convexHull',
    'face_weights_unique', 'meshGeometry_projection_injective',
    'meshGeometry_projection_surjective', 'meshGeometry_projection_bijective',
    'geometric_mesh_perfect_edge', 'geometric_mesh_approximate_edge',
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
        'local_geometry_inputs': ['distinct vertex positions', 'affine independence per face',
                                  'convex hull intersection contained in common face hull',
                                  'cover of every point of the parameter simplex'],
        'global_projection_bijectivity_derived': True,
        'global_inverse_or_matching_map_required_as_input': False,
        'finite_abstract_realization_compactness_derived': True,
        'continuous_weights_derived_from_bijective_geometric_projection': True,
        'nonnegative_normalized_reconstructing_weights_derived': True,
        'single_cell_support_derived': True,
        'projective_reweighting_preserves_single_cell': True,
        'perfect_actual_mesh_edge_joint_TV_lower_bound': '2/3',
        'approximate_actual_mesh_edge_implementation_distance_lower_bound': 'mu/3',
        'concrete_mesh_projection_bijectivity_Lean_verified': False,
        'geometric_mesh_locator_and_continuity_Lean_verified': False,
        'concrete_6545_vertex_rounding_certificates_generated_in_Lean': False,
        'Foundation_machine_execution_certified': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
