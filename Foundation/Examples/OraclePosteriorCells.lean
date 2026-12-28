module

public import Foundation.Crypto.Logic.Polygraph.OraclePosteriorCells
public import Foundation.Examples.ScheduleCertificate
public import Foundation.Symmetric.RandomFunctionMAC.ProofEdits

/-!
# A state-changing square for posterior updates

The mixed state-changing square on the same adaptive MAC, including its
last verification call. The distinct-coupling example in
RandomFunctionMACPosterior concerns the preceding three signing calls.
-/

@[expose] public section

namespace Foundation.Symmetric.RandomFunctionMACPosteriorCells
open Foundation.Probability CryptoOracle CryptoOracle.ProofEdits
open CryptoOracle.RandomOracle CryptoOracle.RandomOracle.Posterior
open CryptoOracle.ProofEdits.PosteriorCells RandomFunctionMACProofEdits

noncomputable def macSquare :=
  joint (localCachedRoutes RandomFunctionMACSchedules.ThreeQueries.attack) []

theorem before_eager :
    macSquare.map Corners.eagerBefore =
      (uniform (Fin 8 → Fin 256)).bind (fun function =>
        ((before RandomFunctionMACSchedules.ThreeQueries.attack).compile []).run
          functionOracle function) :=
  eager_before _ _

theorem before_lazy :
    macSquare.map Corners.lazyBefore =
      (before RandomFunctionMACSchedules.ThreeQueries.attack).run oracle [] [] := lazy_before _ _

theorem after_eager :
    macSquare.map Corners.eagerAfter =
      (uniform (Fin 8 → Fin 256)).bind (fun function =>
        ((cached RandomFunctionMACSchedules.ThreeQueries.attack).compile []).run
          functionOracle function) :=
  eager_after _ _

theorem after_lazy :
    macSquare.map Corners.lazyAfter =
      (cached RandomFunctionMACSchedules.ThreeQueries.attack).run oracle [] [] := lazy_after _ _

theorem same_function (square : Corners (Fin 8) (Fin 256) Bool)
    (supported : square ∈ macSquare.support) :
    square.eagerBefore.state = square.eagerAfter.state ∧
      square.eagerBefore.result = square.lazyBefore.result ∧
      square.eagerBefore.trace = square.lazyBefore.trace ∧
      ∀ input tag, square.lazyBefore.state.lookup input = some tag →
        square.eagerBefore.state input = tag := by
  obtain ⟨eager, _, result, trace, cache⟩ := compatible _ [] square supported
  exact ⟨congrArg Outcome.state eager, result, trace, cache⟩

end Foundation.Symmetric.RandomFunctionMACPosteriorCells
