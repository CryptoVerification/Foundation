module

public import Foundation.Crypto.Meta.Polygraph.FiniteHybrid

meta import Foundation.Crypto.Meta.Polygraph.FiniteHybrid

/-!
# A finite hybrid argument
-/

@[expose] public section

namespace CryptoLogic.General.FiniteHybridExamples

open Backends Foundation.Probability
open scoped ENNReal

noncomputable def games (i : Nat) : ThreeGames.Game :=
  if i = 0 then fun _ A => A false else
    if i = 4 then fun _ A => A true else fun _ A => sampleBit.bind A

private def program : Machine.Program := [.randomBit .output, .halt]

private def native? : Sigma system.Code → Option Machine.Program
  | ⟨.native, p⟩ => some p
  | ⟨.masking, _⟩ | ⟨.interactive, _⟩ => none

-- Check exact programs and indices before and after diagram normalization.
/-- info: true -/
#guard_msgs in
#eval (Crypto.Proof.run (FiniteHybrid.proof 3) program).map
    (fun (i, c) => (i, native? c)) ==
    (List.range 4).map (fun i => (i, some program))

/-- info: true -/
#guard_msgs in
#eval (Crypto.Diagram.run
    (Crypto.Diagram.normalize (Polygraph.FiniteHybrid.proof 3)) program).map
    (fun (i, c) => (i, native? c)) ==
    (List.range 4).map (fun i => (i, some program))

example (k : Nat) (p : Machine.Program) :
    Crypto.Proof.run (FiniteHybrid.proof k) p =
      (List.range (k + 1)).map (fun i => (i, (⟨Kind.native, p⟩ : Sigma system.Code))) :=
  FiniteHybrid.run k p

example (g : Nat → ThreeGames.Game) (k : Nat)
    (ε : Fin (k + 1) → Nat → ℝ≥0∞)
    (h : ∀ i, (nativeObject (ThreeGames.object (g i.val) (g (i.val + 1)))).Bounded
      (fun _ => ()) (ε i)) :
    (nativeObject (ThreeGames.object (g 0) (g (k + 1)))).Bounded
      (fun _ => ()) (fun n => ∑ i, ε i n) := FiniteHybrid.bounded g k ε h

example (g : Nat → ThreeGames.Game) (k : Nat) :
    ((FiniteHybrid.interpretation g).tree (FiniteHybrid.proof k)).extract.length = k + 1 := by
  have h := congrArg List.length
    ((FiniteHybrid.interpretation g).extract_emitted (FiniteHybrid.proof k) [.halt])
  rw [List.length_map, FiniteHybrid.run, List.length_map, List.length_range] at h
  exact h

example : ((FiniteHybrid.interpretation games).loss (FiniteHybrid.proof 3)).eval
    (fun _ _ => (1 : ℝ≥0∞)) 0 = 4 := by
  rw [FiniteHybrid.loss]
  norm_num [Fin.sum_univ_succ]

example (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games 4))).Witness (fun _ => ()) A)
    (size : Nat) :
    ((Crypto.Diagram.runWitnesses (FiniteHybrid.interpretation games)
      (Crypto.Diagram.normalize (Polygraph.FiniteHybrid.proof 3)) A W).map
      (fun out => out.witness.resources size)).sum = 4 * W.resources size := by
  erw [Crypto.Diagram.normalize_witnesses, Polygraph.FiniteHybrid.proof,
    Crypto.Diagram.runWitnesses_ofProof]
  exact FiniteHybrid.witnesses_budget games 3 A W size

end CryptoLogic.General.FiniteHybridExamples
