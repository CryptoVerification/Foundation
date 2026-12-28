module

public import Foundation.Crypto.Diagram.Normalize
public import Foundation.Crypto.Logic.Polygraph.ExperimentSyntax
public import Foundation.Crypto.Meta.General.FiniteHybrid

/-!
# Diagrams for finite hybrids

The diagram is the graphical presentation of the same finite hybrid
proof. Its categorical arrow, code, loss and certificates agree exactly.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.FiniteHybrid

open General General.Backends
open General.FiniteHybrid (parameters context interpretation)
open scoped ENNReal

def proof (length : Nat) : Crypto.Diagram (context (length + 1)) (0, length + 1) () :=
  Crypto.Diagram.ofProof (General.FiniteHybrid.proof length)

theorem cell (length : Nat) :
    Crypto.Diagram.cell (proof length) = (General.FiniteHybrid.proof length).arrow := by
  rw [proof, Crypto.Diagram.cell_eq_arrow, Crypto.Diagram.toProof_ofProof]

theorem run (length : Nat) (code : Machine.Program) :
    Crypto.Diagram.run (proof length) code = (List.range (length + 1)).map
      (fun i => (i, (⟨Kind.native, code⟩ : Sigma system.Code))) :=
  (Crypto.Diagram.run_ofProof (General.FiniteHybrid.proof length) code).trans
    (General.FiniteHybrid.run length code)

theorem loss (games : Nat → ThreeGames.Game) (length : Nat)
    (ε : Fin (length + 1) → Nat → ℝ≥0∞) (n : Nat) :
    (Crypto.Diagram.loss (interpretation games) (proof length)).eval ε n = ∑ i, ε i n := by
  rw [proof, Crypto.Diagram.loss_ofProof, General.FiniteHybrid.loss]

theorem bounded (games : Nat → ThreeGames.Game) (length : Nat)
    (ε : Fin (length + 1) → Nat → ℝ≥0∞)
    (h : ∀ i, (nativeObject (ThreeGames.object (games i.val) (games (i.val + 1)))).Bounded
      (fun _ => ()) (ε i)) :
    (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Bounded
      (fun _ => ()) (fun n => ∑ i, ε i n) := by
  have hb := Crypto.Diagram.bounded (interpretation games) (proof length) ε h
  change (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Bounded
    (fun _ => ()) (fun n => (Crypto.Diagram.loss (interpretation games)
        (proof length)).eval ε n) at hb
  simpa only [loss] using hb

theorem secure (games : Nat → ThreeGames.Game) (length : Nat)
    (h : ∀ i : Fin (length + 1),
      (nativeObject (ThreeGames.object (games i.val) (games (i.val + 1)))).Secure (fun _ => ())) :
    (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Secure (fun _ => ()) := by
  apply Crypto.Diagram.sound (P := parameters) (Γ := context (length + 1))
    (S := General.FiniteHybrid.signature games) (interpretation games) (proof length)
  exact h

theorem witnesses_emitted (games : Nat → ThreeGames.Game) (length : Nat) (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Witness
      (fun _ => ()) A) :
    (Crypto.Diagram.runWitnesses (interpretation games) (proof length) A W).map
      General.CertifiedOutput.emitted = (List.range (length + 1)).map
        (fun i => (i, (⟨Kind.native, W.code⟩ : Sigma system.Code))) :=
  (Crypto.Diagram.runWitnesses_emitted (interpretation games) (proof length) A W).trans
    (run length W.code)

/-- Extracting the composite diagram gives the certificates of its
edge reductions in order, including resources and realization. -/
theorem witnesses_edges (games : Nat → ThreeGames.Game) (length : Nat) (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Witness
      (fun _ => ()) A) :
    Crypto.Diagram.runWitnesses (interpretation games) (proof length) A W =
      List.ofFn (General.FiniteHybrid.edge games (length + 1) (length + 1) A W) :=
  (Crypto.Diagram.runWitnesses_ofProof (interpretation games)
    (General.FiniteHybrid.proof length) A W).trans
    (General.FiniteHybrid.witnesses_edges games length A W)

/-- A zero-edge comparison is an exact reflexivity path. -/
def emptyPath {α : Type} (p : Experiment.Program α) : Experiment.ExactPath p p := .refl p

theorem bounded_zero (game : ThreeGames.Game) :
    (nativeObject (ThreeGames.object game game)).Bounded (fun _ => ()) (fun _ => 0) :=
  General.FiniteHybrid.bounded_zero game

end CryptoLogic.Polygraph.FiniteHybrid
