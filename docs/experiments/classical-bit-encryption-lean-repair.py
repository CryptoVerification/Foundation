"""Replay the targeted Lean build and inspect the axioms of its main results."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair'
NAMESPACE = MODULE + '.'
DECLARATIONS = [
    'mass_lower_of_correctness', 'repair_margin', 'repair_margin_bound', 'repair_fixed',
    'repairedCipher_sound', 'continuous_repairedCipher', 'continuous_perfect_implementation',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    record = {
        'target_module': MODULE,
        'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'finite_key_type_is_arbitrary': True,
        'key_averaged_correctness_supported': True,
        'actual_stochastic_matrix_privacy_and_correctness_checked': True,
        'continuous_signed_repair_and_weighted_implementation_checked': True,
        'sphere_classification_checked': False,
        'topological_nonextension_checked': False,
        'quantitative_repair_distance_checked_in_Lean': False,
        'Foundation_bounded_machine_realization_checked': False,
        'newness_established': False,
        'source_sha256': sources,
    }
    print(json.dumps(record, indent=2))


if __name__ == '__main__':
    main()
