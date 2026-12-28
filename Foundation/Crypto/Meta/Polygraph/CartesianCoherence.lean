module

public import Foundation.Crypto.Diagram.Normalize
public import Foundation.Logic.Polygraph.CartesianLaws

/-!
# Cartesian coherence for cryptographic diagrams

Finite schematic four-dimensional coherence for all cryptographic
structural paths, retaining the exact code, loss and full witness values.
-/

@[expose] public section

open Crypto (CodeSystem)

namespace CryptoLogic.Polygraph.CartesianCoherence
open Foundation.Logic.Polygraph
open General
universe u v a b p
variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Crypto.Params.{a, b, p} L} {Γ : Crypto.Context P}
  {S : Crypto.Signature.{u, v} L} {X F}
  {d e : Crypto.Diagram Γ X F}

def compare (p q : Crypto.Diagram.StructuralPath d e) : Cartesian.Cell4 p q :=
  Cartesian.coherent p q

theorem run_path (path : Crypto.Diagram.StructuralPath d e) (code : K.Code (L.machine X)) :
    Crypto.Diagram.run d code = Crypto.Diagram.run e code := Crypto.Diagram.run_path path code

theorem loss_path (path : Crypto.Diagram.StructuralPath d e) (M : Crypto.Model P S) :
    Crypto.Diagram.loss M d = Crypto.Diagram.loss M e := Crypto.Diagram.loss_path path M

theorem witnesses_path (path : Crypto.Diagram.StructuralPath d e) (M : Crypto.Model P S)
    (A) (W : (S.interpret X).Witness (M.family F) A) :
    Crypto.Diagram.runWitnesses M d A W = Crypto.Diagram.runWitnesses M e A W :=
  Crypto.Diagram.witnesses_path path M A W

end CryptoLogic.Polygraph.CartesianCoherence
