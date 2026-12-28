"""Verify the concrete finite grid complex, face independence, cover, and actual edge characterization."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitGridComplex'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'cumulativeLinear_gridVertex', 'gridChain_affineIndependent', 'gridChain_injective',
    'gridChain_card', 'orderedGridComplex_independent', 'orderedGridComplex_cover',
    'orderedGridComplex_geometry', 'orderedGridComplex_card', 'orderedGridComplex_edge_iff',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'finite_abstract_grid_complex_constructed_in_Lean': True,
        'complex_is_nonempty_subsets_of_valid_ordered_grid_chains': True,
        'each_full_chain_has_exactly_four_distinct_vertices': True,
        'all_faces_affine_independent_derived': True,
        'all_faces_have_at_most_four_vertices': True,
        'all_point_complex_cover_derived': True,
        'actual_edges_characterized_by_single_valid_chain': True,
        'MeshGeometry_inputs_reduced_to_common_face_condition': True,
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
