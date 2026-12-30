module

public import Foundation.SQIsign.PPT
public import Foundation.SQIsign.NoQuery

/-!
# Checks independent of the curve backend

The program signs the empty message, then resubmits it. The same rejection
must be observed in the classical game and in its quantum embedding.
-/

@[expose] public section

namespace SQIsign.Examples

open CHK.PPT Foundation.Probability FiatShamir
open scoped ENNReal
noncomputable section

/-- A finite instruction tree with a single external signing request. -/
def replayCode : Code :=
  .seq (.pair (.pair .nil .nil) .nil) (.seq .ask (.pair .nil .input))

variable (S : Suite)

/-- Reuse the compressed signature exactly as received. -/
def replay : S.Attack Unit := .sign () (fun σ => .submit () σ)

/-- Every external signature is forwarded unchanged, with no host computation. -/
theorem replay_typed (E : Encoding S Unit) (empty : E.message () = .nil)
    (n : Nat) (x : S.Key) :
    E.Implements (replayCode.run n (E.key x)) (replay S) := by
  simp only [replayCode, Code.run, Trace.bind, replay]
  repeat apply Encoding.Implements.step
  have signed := @Encoding.Implements.sign S Unit E ()
  rw [empty] at signed
  apply signed
  intro σ
  repeat apply Encoding.Implements.step
  simpa only [empty] using @Encoding.Implements.submit S Unit E () σ

/-- The static instruction bound does not depend on the input key. -/
theorem polynomial : PolynomiallyBounded replayCode.time := replayCode.polynomial

/-- Correctness of the backend is not needed to rule out a signed message. -/
theorem rejected : S.game (fun _ => replay S) = PMF.pure false := by
  simp [Suite.game, replay, Suite.play, Suite.sign, Query.bind, ROM.run, PMF.bind_const]

/-- The embedded program cannot win even with the coherent oracle available. -/
theorem quantum_rejected [Fintype S.Curve] (idle : S.Register Unit Unit) :
    S.quantumWin idle (fun _ => S.embed idle (replay S)) = 0 := by
  rw [S.classical_eq idle (fun _ => replay S), rejected, winProb_false]

/-- The query can follow a local gate and precede an adaptive measurement. -/
theorem one_query [Fintype S.Curve] (idle : S.Register Unit Unit)
    (g : QROM.Gate (S.Register Unit Unit)) (read : S.Register Unit Unit → Bool)
    (out : S.Key → Bool → S.Signature) :
    let A := fun x : S.Key => (QROM.Program.gate g (.query
      (.measure read fun y => .submit () (out x y))) : S.Quantum Unit Unit)
    S.quantumWin idle A ≤ 9 * S.identificationWin idle A 1 := by
  intro A
  have budget : ∀ x, (A x).Queries 1 := by simp [A, QROM.Program.Queries]
  simpa using S.quantum_bound idle A 1 budget

/-- A one-step simulator is enough for a three-hint transcript batch. -/
theorem bank_order (x : S.Key) (a b : S.protocol.Transcript) (key : Cell)
    (e : S.protocol.Transcript → Cell) :
    Reduction.Run 0 ((Reduction.Bank.phase (.snd .input)).compile (.pair .input .input))
      (.pair key (Reduction.stack e [b, a, a]))
      (fun ts => .pair key (Reduction.stack e ts)) (PMF.pure [a, a, b]) 0 := by
  have h := Reduction.Bank.run (S := S.protocol) (n := 0) (ε := 0)
    (.pair .input .input) (.snd .input) (fun _ t => PMF.pure t) x key e e [a, a, b]
    rfl (Reduction.read_right 0 key e)
  simpa [FiatShamir.Sigma.simulateList, Reduction.cost] using h

/-- All three parameter choices have exactly the prescribed challenge widths. -/
theorem widths : [levelI.bits, levelIII.bits, levelV.bits] = [128, 192, 256] := rfl

/-- If a matrix needs a simultaneous sign change, every entry is negated. -/
theorem canonical :
    normalize (fun _ => (3 : BitVec 2)) = fun _ => (1 : BitVec 2) := by
  funext i
  have h : ¬List.ofFn (fun _ : Fin 4 => (3 : BitVec 2).toNat) ≤
      List.ofFn (fun _ : Fin 4 => (-(3 : BitVec 2)).toNat) := by decide
  rw [normalize, if_neg h]
  rfl

end
end SQIsign.Examples
