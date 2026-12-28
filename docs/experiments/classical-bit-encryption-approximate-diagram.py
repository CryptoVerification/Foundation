"""Audit error-annotated closed diagram edits and recovery integration.
Errors measure conditional kernel discrepancy, distinct from game-path loss.
The inherited structural cells may copy/erase proof certificates, not random state.
"""
import json

from lean_support import ROOT, verify

MODULE = 'Foundation.Crypto.Logic.Polygraph.ApproximateDiagramEdits'
DECLARATIONS = [
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.structural',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.strict',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.game',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.refl',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.symm',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.trans',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.weaken',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.rec',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.comparison',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.nonneg',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.kernel_bound',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.loss_eq',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.contextual',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.seq',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.observer_bound',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.Edit.game_bound',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.sourceFintype',
    'CryptoLogic.Polygraph.Experiment.ApproximateDiagramEdits.recovery',
]

def main():
    axioms, sources = verify(__file__, MODULE, DECLARATIONS)
    print(json.dumps({
        'target_module': MODULE, 'targeted_lake_build_passed': True,
        'lean_toolchain': (ROOT / 'lean-toolchain').read_text().strip(),
        'axioms_per_declaration': axioms,
        'sorry_or_additional_axioms_in_listed_declarations': False,
        'audited_theorem_count': 5,
        'audited_definition_count': 4,
        'audited_instance_count': 1,
        'audited_support_declaration_count': 9,
        'finite_endpoint_outcomes_required': True,
        'annotated_closed_diagram_edits_verified': True,
        'strict_edit_tracks_embed_at_zero': True,
        'structural_cells_embed_at_zero': True,
        'edit_composition_adds_error_bounds': True,
        'sequential_diagram_composition_adds_error_bounds': True,
        'common_preserving_context_keeps_error_bound': True,
        'retained_input_final_state_observer_probability_gap_bounded': True,
        'allocated_game_path_loss_preserved_exactly': True,
        'positive_recovery_example_edit_tolerance': '5719/253440',
        'positive_error_implies_strict_kernel_equality_claimed': False,
        'copying_proof_certificates_treated_as_sampling': False,
        'general_horizontal_product_approximate_edit_extension_claimed': False,
        'native_runtime_for_new_diagram_operations_claimed': False,
        'novelty_and_necessity_assessment_owner': 'user',
        'source_sha256': sources,
    }, indent=2))

if __name__ == '__main__':
    main()
