module

public import Foundation.Crypto.Diagram.Model
public import Foundation.Crypto.Translation

/-!
# Code and loss interpretations of diagrams

The independent code and numeric models evaluate diagrams directly. Reconstruction is proved to
commute with these evaluations.
-/

public section

namespace Crypto.Diagram

universe u v a b p

variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Crypto.Params.{a, b, p} L} {Γ : Crypto.Context P}

theorem code_eval {X F} (d : Diagram Γ X F) :
    d.eval (Crypto.codeModel P Γ.length)
      (fun i code => [(i, ⟨L.machine (Γ.claim i).object, code⟩)]) 0 = (plan d).run := by
  erw [← Foundation.Logic.Polygraph.Diagram.eval_toForest]
  exact Crypto.code_eval (toProof d)

theorem advantage_eval {S : Crypto.Signature.{u, v} L}
    (M : Crypto.Model P S) {X F} (d : Diagram Γ X F) :
    d.eval (Crypto.advantageModel P S Γ.length) (fun i ε n => ε i n) 0 =
      fun ε n => (loss M d).eval ε n := by
  erw [← Foundation.Logic.Polygraph.Diagram.eval_toForest]
  exact Crypto.advantage_eval M (toProof d)

end Crypto.Diagram
