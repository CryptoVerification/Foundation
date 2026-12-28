"""Audit the native one-cell branch used by a future fixed table decoder.

The arbitrary chosen program must satisfy its stated all-branch stopping contract.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Machine.Native.BitChoice'
DECLARATIONS = ['Machine.Program.evalConfigWithin_withSubroutine_haltAt'] + [
    'Machine.NativeBitChoice.' + name for name in [
        'code_length', 'onePrefix_length', 'code_one_layout', 'code_return_halt',
        'zero_prefix_run', 'one_prefix_run', 'run_zero', 'run_one',
        'halts_zero', 'halts_one']]


def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'real_input_bit_is_read_and_consumed': True,
        'joint_physical_tape_law_matches_chosen_branch': True,
        'arbitrary_inherited_input_and_output_tapes_allowed': True,
        'source_all_branch_stopping_contract_required': True,
        'input_precondition': 'The current input cell contains the selected Boolean bit.',
        'native_branch_overhead_bound_steps': 3,
        'compiled_code_length': 'zero.length + one.length + 6',
        'native_cipher_table_compiled': False,
        'entire_sampler_machine_runtime_certified': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
