module

public import Foundation.Crypto.Diagram.Normalize
public import Foundation.Logic.Polygraph.FiniteCompletion

/-!
# A finite coherence basis for cryptographic diagrams

The finite schematic coherence basis acts on cryptographic diagrams.
Every route preserves exactly the emitted codes, chosen loss expression, and
full execution certificate list in its original backend-specific types.
-/

@[expose] public section

open Crypto (CodeSystem)

namespace CryptoLogic.Polygraph.FiniteCoherence

open General
open Foundation.Logic.Polygraph
universe u v a b p

def interpretPath {T : Foundation.Logic.Presentation} {Γ Δ : Foundation.Logic.Context T}
    {f g : Diagram.Composition T Γ Δ} (path : Composition.Finite.Three f g) :
    Diagram.Cell3 (Diagram.denoteComposition f) (Diagram.denoteComposition g) :=
  path.map (S := fun x y => Diagram.StructuralStep x y) Diagram.denoteComposition
    (fun s => Diagram.compositionStep s)

variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Crypto.Params.{a, b, p} L} {Γ : Crypto.Context P}
  {S : Crypto.Signature.{u, v} L} {X F}
  {f g : Diagram.Composition (Crypto.presentation P) Γ
    (Foundation.Logic.Context.singleton ⟨X, F⟩)}

theorem run_path (path : Composition.Finite.Three f g) (code : K.Code (L.machine X)) :
    Crypto.Diagram.run (Diagram.denoteComposition f) code =
      Crypto.Diagram.run (Diagram.denoteComposition g) code :=
  Crypto.Diagram.run_path (interpretPath path) code

theorem loss_path (path : Composition.Finite.Three f g) (M : Crypto.Model P S) :
    Crypto.Diagram.loss M (Diagram.denoteComposition f) =
      Crypto.Diagram.loss M (Diagram.denoteComposition g) :=
  Crypto.Diagram.loss_path (interpretPath path) M

theorem witnesses_path (path : Composition.Finite.Three f g) (M : Crypto.Model P S)
    (A) (W : (S.interpret X).Witness (M.family F) A) :
    Crypto.Diagram.runWitnesses M (Diagram.denoteComposition f) A W =
      Crypto.Diagram.runWitnesses M (Diagram.denoteComposition g) A W :=
  Crypto.Diagram.witnesses_path (interpretPath path) M A W

end CryptoLogic.Polygraph.FiniteCoherence
