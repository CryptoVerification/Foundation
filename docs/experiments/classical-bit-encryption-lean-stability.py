"""Replay the quantitative Lean proof and inspect its principal axiom dependencies."""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepairStability'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'parts_distance', 'normalized_distance_mul', 'repair_distance_mul',
    'contrast_distance_le_joint', 'perfect_jointTV', 'repairedCipher_stable',
]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS, NAMESPACE)
    print(json.dumps({
        'target_module': MODULE,
        'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'finite_key_type_is_arbitrary': True,
        'metric': 'maximum over the two messages of joint key/ciphertext total variation',
        'margin_premise': 'each cipher has privacy_TV + 2*key_averaged_correctness_error <= 1-margin',
        'quantitative_conclusion': 'repaired_joint_TV <= 2*original_internal_TV/margin',
        'signed_to_actual_joint_distribution_distance_identity_checked': True,
        'attacker_without_key_advantage_identified_with_internal_metric': False,
        'topological_nonextension_checked': False,
        'finite_boundary_obstruction_checked': False,
        'Foundation_bounded_machine_realization_checked': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
