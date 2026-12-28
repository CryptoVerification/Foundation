module

public import Foundation.Crypto.Diagram.Model

/-!
# Execution witnesses for diagram outputs

Every emitted code is the code carried by its full execution certificate. Resource types,
values, stopping proofs, and distribution realizations are inherited from the explicitly
selected reconstructed proof tree.
-/

@[expose] public section

namespace Crypto.Diagram

universe u v a b p

variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Crypto.Params.{a, b, p} L} {Γ : Crypto.Context P}
  {S : Crypto.Signature.{u, v} L}

/-- Carry a witness through the diagram to the branches of its recovered proof. -/
def runWitnesses (M : Crypto.Model P S) {X F} (d : Diagram Γ X F)
    (A) (W : (S.interpret X).Witness (M.family F) A) :=
  M.runWitnesses (toProof d) A W

theorem runWitnesses_emitted (M : Crypto.Model P S) {X F}
    (d : Diagram Γ X F) (A) (W : (S.interpret X).Witness (M.family F) A) :
    (runWitnesses M d A W).map CryptoLogic.General.CertifiedOutput.emitted = run d W.code :=
  M.runWitnesses_emitted (toProof d) A W

@[simp] theorem runWitnesses_ofProof (M : Crypto.Model P S) {X F}
    (d : Crypto.Proof Γ X F) (A) (W : (S.interpret X).Witness (M.family F) A) :
    runWitnesses M (ofProof d) A W = M.runWitnesses d A W := by
  simp [runWitnesses]

end Crypto.Diagram
