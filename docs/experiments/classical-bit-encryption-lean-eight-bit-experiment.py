"""Audit the exact eight-bit joint encryption experiment and its distance.

The observations retain the key. No machine execution bound is asserted.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitEightBitExperiment'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = [
    'table_signed_nonneg_iff', 'tableEncryptBit_probability', 'tableEncryptBit_correct',
    'tableEncryptBit_atom_factor', 'tableEightBitLaw_atom', 'tableEightBitJointDistance_eq_jointTV',
]


def main():
    axioms, sources = verify(
        __file__, MODULE, DECLARATIONS, NAMESPACE,
        prerequisites=(
            'classical-bit-encryption-lean-eight-bit-sampler.py',
        ),
    )
    print(json.dumps({
        'target_module': MODULE,
        'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'grid_vertex_settings': 6545,
        'independent_uniform_bits': 8,
        'key_labels': 5,
        'exact_joint_key_ciphertext_atom_law_verified': True,
        'encryption_and_decryption_are_same_computable_involution': True,
        'finite_experiment_distance_equals_existing_joint_TV': True,
        'distance_retains_secret_key_label': True,
        'Foundation_machine_execution_certified': False,
        'Foundation_machine_runtime_bound_certified': False,
        'all_edge_upper_bound_verified_by_this_record': False,
        'unrestricted_cryptographic_security_separation': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
