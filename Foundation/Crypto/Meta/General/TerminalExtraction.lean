module

public import Foundation.Crypto.Terminal.Model

/-!
# Extraction for rules with no premises

A terminal-aware extraction has two lists. Only hypothesis occurrences emit reductions. Every
terminal occurrence retains a full execution packet for its own input, even when no reductions
are emitted.
-/

@[expose] public section

open Crypto (CodeSystem)

namespace Crypto.Terminal
open CryptoLogic

universe j r u v w
variable {K : Crypto.CodeSystem} {J : Type j} {m : J → K.Machine}
  {R : Rules.{j, r} K m} {X : ∀ a, Experiment.{u, v} K (m a)}

theorem collect_mem {α : Type w} {k : Nat} {xs : Fin k → List α}
    (i : Fin k) {x : α} (h : x ∈ xs i) : x ∈ collect xs :=
  List.mem_flatten.mpr ⟨xs i, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩

theorem collect_empty {α : Type w} {k : Nat} (h : k = 0) (xs : Fin k → List α) :
    collect xs = [] := by
  subst k
  exact collect_zero xs

/-- A hypothesis position together with the adversary and witness reaching it. -/
structure Output (X : ∀ a, Experiment.{u, v} K (m a)) (Γ : R.Ctx) where
  /-- The hypothesis reached by a branch that remains open. -/
  index : Fin Γ.length
  /-- The adversary and execution witness delivered to that hypothesis. -/
  packet : (X (Γ.claim index)).Packet

/-- Project the code from the packet at a hypothesis position. -/
def Output.emitted {Γ : R.Ctx} (out : Output X Γ) : R.Code Γ :=
  ⟨out.index, out.packet.2.code⟩

/-- A visit to a nullary rule, with the packet that reached its conclusion. -/
structure Endpoint (R : Rules.{j, r} K m) (X : ∀ a, Experiment.{u, v} K (m a)) where
  /-- The rule closing this branch. -/
  rule : R.Name
  /-- The closing rule has no premises. -/
  nullary : R.arity rule = 0
  /-- The execution data at the conclusion of the closing rule. -/
  packet : (X (R.conclusion rule)).Packet

namespace Semantics

variable (M : Semantics R X) {Γ : R.Ctx} {a : J}

/-- Collect packets at hypothesis leaves. Nullary rules contribute no code outputs. -/
def outputs : {a : J} → R.Proof Γ a → (X a).Packet → List (Output X Γ)
  | _, .hypothesis i, p => [⟨i, p⟩]
  | _, .apply r children, p =>
    collect fun i => outputs (children i) ((M.branch r i).map p)

/-- Collect packets at nullary rules in the traversal order of the proof. -/
def endpoints : {a : J} → R.Proof Γ a → (X a).Packet → List (Endpoint R X)
  | _, .hypothesis _, _ => []
  | _, .apply r children, p =>
    if h : R.arity r = 0 then [⟨r, h, p⟩]
    else collect fun i => endpoints (children i) ((M.branch r i).map p)

theorem emitted (d : R.Proof Γ a) (p : (X a).Packet) :
    (M.outputs d p).map Output.emitted = Rules.emit d p.2.code := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun a d => ∀ p : (X a).Packet,
      (M.outputs d p).map Output.emitted = Rules.emit d p.2.code)
    (fun _ _ => rfl) (fun r children ih p => ?_) d p
  rw [outputs, collect_map, Rules.emit]
  apply congrArg collect
  funext i
  rw [ih, (M.branch r i).code]

theorem outputs_close (r : R.Name) (h : R.arity r = 0) (p : (X (R.conclusion r)).Packet) :
    M.outputs (R.close r h (Γ := Γ)) p = [] := by
  rw [Rules.close, Foundation.Logic.Derivation.cutRule_eq, outputs]
  exact collect_empty h _

theorem endpoints_close (r : R.Name) (h : R.arity r = 0) (p : (X (R.conclusion r)).Packet) :
    M.endpoints (R.close r h (Γ := Γ)) p = [⟨r, h, p⟩] := by
  rw [Rules.close, Foundation.Logic.Derivation.cutRule_eq, endpoints, dif_pos h]

/-- Erasing *all* reductions cannot erase the whole proof. -/
theorem endpoint_of_no_outputs (d : R.Proof Γ a) (p : (X a).Packet)
    (empty : M.outputs d p = []) : ∃ t, t ∈ M.endpoints d p := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun a d => ∀ p : (X a).Packet,
      M.outputs d p = [] → ∃ t, t ∈ M.endpoints d p)
    (fun _ _ h => by simp [outputs] at h) (fun r children ih p h => ?_) d p empty
  rw [outputs] at h
  rw [endpoints]
  split
  next h => exact ⟨_, List.mem_cons_self⟩
  next hn =>
    let i : Fin (R.arity r) := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hempty : M.outputs (children i) ((M.branch r i).map p) = [] := by
      cases he : M.outputs (children i) ((M.branch r i).map p) with
      | nil => rfl
      | cons x xs =>
        have hx : x ∈ collect (fun k => M.outputs (children k) ((M.branch r k).map p)) :=
          collect_mem i (by rw [he]; exact List.mem_cons_self)
        rw [h] at hx
        contradiction
    obtain ⟨t, ht⟩ := ih i _ hempty
    exact ⟨t, collect_mem i ht⟩

/-- The source witness and at least one actually realized terminal remain
available when the pure compiler returns an empty list. -/
theorem execution_of_empty (E : M.Realized) (d : R.Proof Γ a) (p : (X a).Packet)
    (empty : Rules.run d p.2.code = []) :
    (X a).object.execution.ExecutesWithin (X a).family p.2.code p.2.resources ∧
    (X a).object.execution.Realizes (X a).family p.1 p.2.code p.2.resources ∧
    ∃ t ∈ M.endpoints d p, ∀ n,
      (E t.rule t.nullary).actual t.packet.2.code t.packet.2.resources false n =
        (E t.rule t.nullary).actual t.packet.2.code t.packet.2.resources true n := by
  rw [Rules.run, ← M.emitted] at empty
  simp only [List.map_eq_nil_iff] at empty
  obtain ⟨t, h⟩ := M.endpoint_of_no_outputs d p empty
  exact ⟨p.2.executes, p.2.realizes, t, h, (E t.rule t.nullary).equal t.packet⟩

end Semantics
end Crypto.Terminal

namespace Crypto.Terminal
open CryptoLogic

open General
universe a b p u v
variable {K : CodeSystem} {L : Crypto.Language.{a, b} K}
  {P : Params.{a, b, p} L} {S : Crypto.Signature.{u, v} L} (M : Model P S)

/-- A derivation built only from ordinary rules does not silently acquire
terminal witnesses when interpreted in the new calculus. -/
theorem ordinary_endpoints {Γ : Crypto.Context P} {a : Claim P}
    (d : (ordinary P).Proof Γ a) (p : (interpreted M a).Packet) :
    (ordinarySemantics M).endpoints d p = [] := by
  cases (ordinarySemantics M).endpoints d p with
  | nil => rfl
  | cons endpoint _ =>
    obtain ⟨r, h, _⟩ := endpoint
    cases r <;> contradiction

theorem ordinary_run_ne_nil {Γ : Crypto.Context P} {X F}
    (d : Crypto.Proof Γ X F) (code : K.Code (L.machine X)) :
    Rules.run (R := ordinary P) d code ≠ [] := by
  rw [ordinary_run]
  exact Crypto.Proof.run_ne_nil d code

end Crypto.Terminal
