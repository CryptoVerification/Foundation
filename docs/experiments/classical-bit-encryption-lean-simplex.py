"""Replay local four-point jump certificates and inspect their Lean axioms."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitSimplexCertificate'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'four_weights_large', 'unit_barycenter_diameter', 'unit_barycenter_pair',
    'perfect_simplex_jump', 'approximate_simplex_jump', 'sharpTetrahedron_barycenter',
    'sharpTetrahedron_joint_bound', 'sharpTetrahedron_attains',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE,
        'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'certificate': 'four unit signed vectors, nonnegative coefficients summing to one, zero weighted mean',
        'perfect_cipher_joint_TV_pair_lower_bound': '2/3',
        'approximate_cipher_internal_TV_pair_lower_bound': 'margin/3',
        'actual_joint_probability_distance_used': True,
        'explicit_sharp_certificate_checked': True,
        'sharp_certificate_has_nondyadic_probabilities': True,
        'zero_barycenter_extracted_from_boundary': False,
        'Caratheodory_reduction_checked': False,
        'topological_nonextension_checked': False,
        'Foundation_bounded_machine_realization_checked': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
