"""Replay concrete tetrahedral boundary zero-avoidance and normalization checks."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitTetrahedralBoundary'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'coordinate_separates_zero', 'sharpTetrahedron_face_avoids_zero',
    'sharpEdgeMidpoint_coordinates', 'sharpEdgeMidpoint_mass', 'sharpEdgeMidpoint_normalized',
    'interpolate_sharp_midpoint', 'sharp_boundary_midpoint_nonunit',
    'sharp_boundary_midpoint_normalized', 'sharp_boundary_conditional_edge',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'all_proper_tetrahedron_faces_avoid_zero': True,
        'certificate': 'a coordinate absent from the face is identically 1/6 on its convex hull',
        'actual_boundary_midpoint_interpolation_checked': True,
        'raw_midpoint_l1_mass': '2/3',
        'normalized_midpoint_coordinates': ['-1/4', '-1/4', '1/4', '1/4'],
        'raw_unit_mass_boundary_requirement_demonstrably_unnecessary': True,
        'conditional_edge_api_application_checked': True,
        'conditional_edge_application_proves_boundary_nonnullity': False,
        'concrete_boundary_nonnullity_checked': False,
        'probabilities_include_nondyadic_one_sixth': True,
        'Foundation_bounded_machine_realization_checked': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
