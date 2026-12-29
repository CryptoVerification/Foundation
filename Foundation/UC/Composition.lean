module

public import Foundation.UC.Parallel

/-!
# Subprotocol replacement

Outer honest code may call its subprotocol repeatedly and retain private state. Moving
the network converter past this code preserves the complete output law.
-/

@[expose] public section

namespace UC

open scoped ENNReal

variable {H K A B : Port} {X : Type}

/-- Exchange port tags without changing the order of activations. -/
def Script.swap (p : Script (H ⊞ A) X) : Script (A ⊞ H) X :=
  match p with
  | .done x => .done x
  | .draw μ k => .draw μ fun x => (k x).swap
  | .ask (.inl q) k => .ask (.inr q) fun r => (k r).swap
  | .ask (.inr q) k => .ask (.inl q) fun r => (k r).swap

namespace World

/-- Exchange the interfaces, keeping the common state. -/
def swap (W : World H A) : World A H := ⟨W.State, W.init, W.adversary, W.honest⟩

theorem exec_swap (W : World H A) (Z : Environment A H) : W.swap.exec Z = W.exec Z.swap := by
  have h : ∀ s : W.State, Z.run W.swap.handler s = Z.swap.run W.handler s := by
    intro s
    induction Z generalizing s with
    | done => rfl
    | draw μ _ ih => exact congrArg (PMF.bind μ) (funext fun x => ih x s)
    | ask q _ ih =>
      cases q with
      | inl q => exact congrArg (PMF.bind (W.adversary q s)) (funext fun r => ih r.1 r.2)
      | inr q => exact congrArg (PMF.bind (W.honest q s)) (funext fun r => ih r.1 r.2)
  exact congrArg (PMF.bind W.init) (funext fun s => congrArg (PMF.map Prod.fst) (h s))

/-- An outer protocol uses only the honest interface of its subprotocol. -/
noncomputable def wrap (W : World H A) (p : Converter H K) := (W.swap.plug p).swap

variable {W V : World H A} {ε : ℝ≥0∞}

theorem Near.swap (h : W.Near V ε) : W.swap.Near V.swap ε := by
  intro Z
  unfold accept
  rw [exec_swap, exec_swap]
  exact h _

theorem Near.wrap (h : W.Near V ε) (p : Converter H K) :
    (W.wrap p).Near (V.wrap p) ε :=
  (h.swap.plug p).swap

theorem exec_wrap_plug (W : World H A) (a : Converter A B) (p : Converter H K)
    (Z : Environment K B) :
    ((W.plug a).wrap p).exec Z = ((W.wrap p).plug a).exec Z := by
  apply exec_eq (W := (W.plug a).wrap p) (V := (W.wrap p).plug a)
    (fun s => ((s.1.1, s.2), s.1.2))
  · simp only [wrap, swap, plug, joint, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
  all_goals
    rintro q ⟨⟨s, t⟩, u⟩
    simp only [wrap, swap, plug, install, Script.run_onLeft, onLeft, PMF.map_comp,
      Function.comp_def, Prod.map, id]

end World
end UC
