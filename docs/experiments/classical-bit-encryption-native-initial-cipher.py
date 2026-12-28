"""Audit ordinary raw-input execution of the controlled native cipher.

This additionally proves the observation law from Configuration.initial.
It does not assert polynomial compiler size or unrestricted caller guarantees.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Machine.Native.ControlledCipherInitial'
DECLARATIONS = [
    'Machine.NativeUniformSequence.code_length', 'Machine.NativeUniformSequence.run',
    'Machine.NativeUniformSequence.stops', 'Machine.NativeBitGenerator.afterRead_blankBlock',
    'Machine.NativeBitGenerator.blankBlock_written_move',
    'Machine.NativeBitGenerator.preload_moveLeft_cons', 'Machine.NativeBitGenerator.coin_run',
    'Machine.NativeBitGenerator.coin_stops', 'Machine.NativeBitGenerator.back_run',
    'Machine.NativeBitGenerator.back_stops', 'Machine.NativeBitGenerator.code_length',
    'Machine.NativeBitGenerator.code_stops', 'Machine.NativeBitGenerator.run',
    'Machine.NativeBitDecoderTotal.stops_mono', 'Machine.NativeBitDecoderTotal.blank_run',
    'Machine.NativeBitDecoderTotal.compile_stops_everywhere',
    'Machine.NativeBitDecoderTotal.private_payload_stops_everywhere',
    'Machine.NativeRandomPrivateResult.code_stops',
    'Machine.NativeRandomPrivateResult.code_length_bound', 'Machine.NativeRandomPrivateResult.run',
    'Machine.NativeRandomPrivateResult.observe_finish',
    'Machine.NativeRandomPrivateResult.observed_run',
    'Machine.NativeRandomPrivateResult.haltsWithin',
    'Machine.NativeRandomPrivateResult.polynomial_time',
    'Machine.NativeRandomPrivateResult.eight_bit_stops',
    'Machine.NativeRandomPrivateResult.eight_bit_code_length_bound',
    'Machine.NativeEightBitCipher.decode_encodeKey', 'Machine.NativeEightBitCipher.observe_control',
    'Machine.NativeEightBitCipher.law', 'Machine.NativeEightBitCipher.stops',
    'Machine.NativeEightBitCipher.haltsWithin', 'Machine.NativeEightBitCipher.polynomial_time',
    'Machine.NativeEightBitCipher.code_length_bound', 'Machine.EightBitCipherControl.block_request',
    'Machine.EightBitCipherControl.parseRequest_request',
    'Machine.NativeControlledEightBitCipher.halt_stops',
    'Machine.NativeControlledEightBitCipher.leaves_stops',
    'Machine.NativeControlledEightBitCipher.leaves_length_bound',
    'Machine.NativeControlledEightBitCipher.code_def',
    'Machine.NativeControlledEightBitCipher.code_stops',
    'Machine.NativeControlledEightBitCipher.code_length_bound',
    'Machine.NativeControlledEightBitCipher.leaves_request',
    'Machine.NativeControlledEightBitCipher.law',
    'Machine.NativeControlledEightBitCipher.haltsWithin',
    'Machine.NativeControlledEightBitCipher.polynomial_time',
]
DECLARATIONS += ['Machine.NativeControlledCipherInitial.' + name for name in [
    'preload_equivalent', 'preload_empty', 'blank_workspace', 'entry_equivalent',
    'observe_equivalent', 'law']]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'one_fixed_native_program_for_all_control_points_and_messages': True,
        'native_fair_random_bit_count': 8,
        'control_input_bit_count': 19,
        'private_key_bit_count': 3,
        'ciphertext_output_bit_count': 1,
        'exact_formatted_entry_observation_law_verified': True,
        'observation': 'joint key label and ciphertext; includes secret key',
        'random_generator_runtime_bound': '7*n+1',
        'random_generator_code_length': '11*n+1',
        'fixed_payload_runtime_bound': '10*n+11',
        'fixed_eight_bit_payload_runtime_bound': 91,
        'common_controlled_program_runtime_bound': 148,
        'common_program_code_length_bound': 'code.length+6 <= 3932*2^19',
        'code_size_polynomial_in_control_width_claimed': False,
        'all_raw_inputs_termination_verified': True,
        'raw_initial_input_observation_law_verified': True,
        'raw_initial_input_requires_explicit_reserved_blank_cells': False,
        'control_and_coin_history_retained_privately': True,
        'arbitrary_full_tape_caller_distance_bound_verified': False,
        'continuing_caller_integration_verified': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
