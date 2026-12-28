"""Replay a concrete tetrahedral obstruction, including its prior-work Brouwer dependency."""
import argparse
import hashlib
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitBrouwerObstruction'
NAMESPACE = 'Foundation.Crypto.Semantics.Probability.ClassicalBitRepair.'
DECLARATIONS = ['Brouwer'] + [NAMESPACE + name for name in [
    'positive_negative_of_zero_sum', 'negative_coordinate', 'sharpAffine_ne_zero_at_boundary',
    'sharp_normalized_extension_forces_zero', 'sharpTetrahedron_entry',
    'sharpAffine_eq_weighted_labels', 'sharpAffine_bias', 'sharpAffine_center_zero',
    'sharp_parameterized_perfect_edge', 'sharp_parameterized_approximate_edge']]


def verify_sources(vendor):
    """Verify the local files and reconstruct the exact version published upstream."""
    origin = json.loads((vendor / 'ORIGIN.json').read_text())
    if set(origin['files']) != {path.name for path in vendor.glob('*.lean')}:
        raise ValueError('Brouwer source files do not match ORIGIN.json')
    for name, hashes in origin['files'].items():
        source = (vendor / name).read_bytes()
        if hashlib.sha256(source).hexdigest() != hashes['local_sha256']:
            raise ValueError(f'Changed vendored file: {name}')
        _, separator, body = source.partition(b'\n@[expose] public section\n')
        imports = ''.join(f'import {module}\n' for module in hashes['original_imports'])
        if not separator or hashlib.sha256(imports.encode() + body).hexdigest() != hashes['original_sha256']:
            raise ValueError(f'Cannot reconstruct the upstream source: {name}')
    return origin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-sources', action='store_true', help='Only verify the vendored files')
    args = parser.parse_args()
    vendor = ROOT / 'Foundation/ThirdParty/Brouwer'
    origin = verify_sources(vendor)
    if args.check_sources:
        return
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'prior_work': {'repository': origin['repository'], 'commit': origin['commit'],
                       'license': origin['license'], 'only_imports_and_headers_changed': True,
                       'brouwer_standard_simplex_statement_checked': True},
        'axioms_per_theorem': axioms,
        'sorry_or_additional_axioms_in_listed_theorems': False,
        'concrete_domain': 'standard real three-simplex on four vertices',
        'boundary': 'normalized four-key affine labels, coordinate 1/6 - (2/3)*x_i',
        'concrete_extension_has_zero_without_nonnullity_premise': True,
        'affine_boundary_matches_original_cipher_labels': True,
        'explicit_admissible_affine_map_and_center_zero_checked': True,
        'perfect_edge_joint_TV_lower_bound': '2/3',
        'approximate_edge_internal_TV_lower_bound': 'margin/3',
        'continuous_mesh_parameterization_and_boundary_agreement_remain_premises': True,
        'concrete_refined_mesh_parameterization_constructed': False,
        'nullhomotopy_to_extension_bridge_or_Nullhomotopic_negation_checked': False,
        'Foundation_bounded_machine_realization_checked': False,
        'infinity_categories_shown_necessary': False,
        'newness_established': False,
        'source_sha256': sources,
    }, indent=2))


if __name__ == '__main__':
    main()
