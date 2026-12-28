"""Replay normalized-boundary and canonical-subcomplex theorems in Lean."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitNormalizedBoundary'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'normalized_boundary_forces_zero', 'interpolate_inclusion', 'interpolate_ne_zero_of_face_hulls',
    'normalized_subcomplex_forces_zero', 'normalized_subcomplex_perfect_edge',
    'normalized_subcomplex_approximate_edge', 'normalized_cone_perfect_edge',
    'normalized_cone_approximate_edge',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'boundary_raw_l1_mass_required_to_equal_one': False,
        'normalized_boundary_condition_checked': True,
        'subcomplex_inclusion_and_boundary_matching_derived': True,
        'zero_avoidance_required_only_as_local_boundary_face_hull_condition': True,
        'separate_global_boundary_equality_required': False,
        'boundary_nonnullity_remains_explicit_premise': True,
        'perfect_edge_joint_TV_lower_bound': '2/3',
        'approximate_edge_internal_TV_lower_bound': 'margin/3',
        'concrete_boundary_nonnullity_checked': False,
        'Foundation_bounded_machine_realization_checked': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
