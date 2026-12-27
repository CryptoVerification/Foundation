import Foundation.Crypto.Meta.General.FiniteHybrid
import Foundation.Crypto.Meta.Polygraph.Normalization
import Foundation.Crypto.Logic.Polygraph.ExperimentSyntax

/-! The diagram is the graphical presentation of the same finite hybrid
proof. Its categorical arrow, code, loss and certificates agree exactly. -/
namespace CryptoLogic.Polygraph.FiniteHybrid

open General General.Backends
open General.FiniteHybrid (parameters context interpretation)
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def proof (length : Nat) : Derivation parameters (context (length + 1)) (0, length + 1) () :=
  Derivation.ofPresented (General.FiniteHybrid.proof length)

theorem cell (length : Nat) :
    Derivation.cell (proof length) = (General.FiniteHybrid.proof length).arrow := by
  rw [proof, Derivation.cell_eq_arrow, Derivation.toPresented_ofPresented]

theorem run (length : Nat) (code : Machine.Program) :
    Derivation.run (proof length) code = (List.range (length + 1)).map
      (fun i => (i, (⟨Kind.native, code⟩ : Sigma system.Code))) := by
  rw [proof, Derivation.run_ofPresented, General.FiniteHybrid.run]

theorem loss (games : Nat → ThreeGames.Game) (length : Nat)
    (ε : Fin (length + 1) → Nat → ℝ≥0∞) (n : Nat) :
    (Derivation.loss (interpretation games) (proof length)).eval ε n = ∑ i, ε i n := by
  rw [proof, Derivation.loss_ofPresented, General.FiniteHybrid.loss]

theorem bounded (games : Nat → ThreeGames.Game) (length : Nat)
    (ε : Fin (length + 1) → Nat → ℝ≥0∞)
    (h : ∀ i, (nativeObject (ThreeGames.object (games i.val) (games (i.val + 1)))).Bounded
      (fun _ => ()) (ε i)) :
    (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Bounded
      (fun _ => ()) (fun n => ∑ i, ε i n) := by
  have hb := Derivation.bounded (interpretation games) (proof length) ε h
  change (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Bounded
    (fun _ => ()) (fun n => (Derivation.loss (interpretation games) (proof length)).eval ε n) at hb
  simpa only [loss] using hb

theorem secure (games : Nat → ThreeGames.Game) (length : Nat)
    (h : ∀ i : Fin (length + 1),
      (nativeObject (ThreeGames.object (games i.val) (games (i.val + 1)))).Secure (fun _ => ())) :
    (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Secure (fun _ => ()) := by
  apply Derivation.sound (P := parameters) (Γ := context (length + 1))
    (S := General.FiniteHybrid.signature games) (interpretation games) (proof length)
  exact h

theorem witnesses_emitted (games : Nat → ThreeGames.Game) (length : Nat) (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Witness
      (fun _ => ()) A) :
    (Derivation.runWitnesses (interpretation games) (proof length) A W).map
      General.CertifiedOutput.emitted = (List.range (length + 1)).map
        (fun i => (i, (⟨Kind.native, W.code⟩ : Sigma system.Code))) := by
  rw [Derivation.runWitnesses_emitted, run]

/-- Extracting the composite diagram gives the certificates of its
edge reductions in order, including resources and realization. -/
theorem witnesses_edges (games : Nat → ThreeGames.Game) (length : Nat) (A)
    (W : (nativeObject (ThreeGames.object (games 0) (games (length + 1)))).Witness
      (fun _ => ()) A) :
    Derivation.runWitnesses (interpretation games) (proof length) A W =
      List.ofFn (General.FiniteHybrid.edge games (length + 1) (length + 1) A W) := by
  rw [proof, Derivation.runWitnesses_ofPresented, General.FiniteHybrid.witnesses_edges]

/-- A zero-edge comparison is an exact reflexivity path. -/
def emptyPath {α : Type} (p : Experiment.Program α) : Experiment.ExactPath p p := .refl p

theorem bounded_zero (game : ThreeGames.Game) :
    (nativeObject (ThreeGames.object game game)).Bounded (fun _ => ()) (fun _ => 0) :=
  General.FiniteHybrid.bounded_zero game

end CryptoLogic.Polygraph.FiniteHybrid
