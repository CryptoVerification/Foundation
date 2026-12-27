import Foundation.Crypto.Logic.Presented.TerminalInterpretation

/-! A terminal-aware extraction has two lists. Only hypothesis occurrences
emit reductions. Every terminal occurrence retains a full execution packet
for its own input, even when no reductions are emitted. -/

namespace CryptoLogic.Presented.Terminal

universe j r u v w
set_option backward.isDefEq.respectTransparency false
variable {K : General.CodeSystem} {J : Type j} {m : J → K.Machine}
  {R : Rules.{j,r} K m} {X : ∀ a, Experiment.{u,v} K (m a)}

theorem collect_mem {α : Type w} {k : Nat} {xs : Fin k → List α}
    (i : Fin k) {x : α} (h : x ∈ xs i) : x ∈ collect xs :=
  List.mem_flatten.mpr ⟨xs i, List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩

theorem collect_empty {α : Type w} {k : Nat} (h : k = 0) (xs : Fin k → List α) :
    collect xs = [] := by
  subst k
  exact collect_zero xs

structure Output (X : ∀ a, Experiment.{u,v} K (m a)) (Γ : R.Ctx) where
  index : Fin Γ.length
  packet : (X (Γ.claim index)).Packet

def Output.emitted {Γ : R.Ctx} (out : Output X Γ) : R.Code Γ :=
  ⟨out.index, out.packet.2.code⟩

structure Endpoint (R : Rules.{j,r} K m) (X : ∀ a, Experiment.{u,v} K (m a)) where
  rule : R.Name
  nullary : R.arity rule = 0
  packet : (X (R.conclusion rule)).Packet

namespace Semantics

variable (M : Semantics R X) {Γ : R.Ctx} {a : J}

def outputs : {a : J} → R.Proof Γ a → (X a).Packet → List (Output X Γ)
  | _, .hypothesis i, p => [⟨i, p⟩]
  | _, .apply r children, p =>
    collect fun i => outputs (children i) ((M.branch r i).map p)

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
end CryptoLogic.Presented.Terminal

namespace CryptoLogic.Presented.Terminal

open General
universe a b p u v
variable {K : CodeSystem} {L : General.Language.{a,b} K}
  {P : Parameters.{a,b,p} L} {S : General.Signature.{u,v} L} (M : Interpretation P S)

/-- A derivation built only from ordinary rules does not silently acquire
terminal witnesses when interpreted in the new calculus. -/
theorem ordinary_endpoints {Γ : Presented.Context P} {a : Claim P}
    (d : (ordinary P).Proof Γ a) (p : (interpreted M a).Packet) :
    (ordinarySemantics M).endpoints d p = [] := by
  cases (ordinarySemantics M).endpoints d p with
  | nil => rfl
  | cons endpoint _ =>
    obtain ⟨r,h,_⟩ := endpoint
    cases r <;> contradiction

theorem ordinary_run_ne_nil {Γ : Presented.Context P} {X F}
    (d : Presented.Derivation P Γ X F) (code : K.Code (L.machine X)) :
    Rules.run (R := ordinary P) d code ≠ [] := by
  rw [ordinary_run]
  exact Presented.Derivation.run_ne_nil d code

end CryptoLogic.Presented.Terminal
