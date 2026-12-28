"""Audit finite-word native decoding and private key/ciphertext placement.

The generic compiler has a uniform native-leaf stopping premise; the private
three-bit-key/one-bit-output specialization discharges it with nine instructions.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Machine.Native.PrivateBitResult'
DECLARATIONS = ['Machine.NativeBitDecisionTree.' + name for name in [
    'preload_moveRight_cons', 'afterRead_cons', 'run_selected',
    'finishControl_overwrite', 'compile_contract', 'compile_halts',
    'compile_run', 'compile_length_bound']] + [
    'Machine.NativePrivateBitResult.' + name for name in [
        'code_length', 'run', 'stops', 'writeKey_buffer', 'writeOutput_buffer',
        'compiled_halts', 'compiled_run', 'compiled_length_bound',
        'afterRead_keyBuffer', 'finish_buffers', 'compiled_buffers_run']]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'one_fixed_native_code_per_fixed_payload_table': True,
        'exact_joint_physical_configuration_law_verified': True,
        'arbitrary_retained_input_and_output_frames_and_suffixes': True,
        'generic_uniform_native_leaf_stopping_contract_required': True,
        'private_payload_leaf_stopping_contract_discharged': True,
        'input_format': 'n real input bits; buffered placement reserves three private key cells and one output cell, followed by arbitrary suffixes.',
        'generic_runtime_bound_steps': 'T + 3*n',
        'generic_code_length_bound': 'code.length + 6 <= (L + 6) * 2^n',
        'private_key_bit_count': 3,
        'ciphertext_output_bit_count': 1,
        'private_payload_leaf_steps': 9,
        'private_payload_decoder_runtime_bound_steps': '9 + 3*n',
        'private_payload_decoder_code_length_bound': 'code.length + 6 <= 15 * 2^n',
        'read_word_is_retained_in_private_input_history': True,
        'native_fair_random_generator_connected': False,
        'five_key_label_encoding_instantiated': False,
        'native_cipher_table_compiled': False,
        'entire_sampler_machine_runtime_certified': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
