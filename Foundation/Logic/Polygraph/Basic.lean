module

public import Foundation.Logic.Translation

/-!
# Diagrams for finite-arity rules

Typed, bracketed expressions for finite-input inference diagrams. Structural maps refer to
logical assumptions, not to executions or private states. These expressions have not been
quotiented by the laws of a strict 2-category.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph

universe j r

namespace Context

/-- Concatenate two contexts, placing every position of the first before those of the second. -/
abbrev append {T : Presentation.{j, r}} (Γ Δ : Logic.Context T) : Logic.Context T where
  length := Γ.length + Δ.length
  claim := Fin.addCases Γ.claim Δ.claim

theorem append_left {T : Presentation.{j, r}} (Γ Δ : Logic.Context T) (i : Fin Γ.length) :
    (append Γ Δ).claim (Fin.castAdd Δ.length i) = Γ.claim i := by
  simp

theorem append_right {T : Presentation.{j, r}} (Γ Δ : Logic.Context T) (i : Fin Δ.length) :
    (append Γ Δ).claim (Fin.natAdd Γ.length i) = Δ.claim i := by
  simp

end Context

/-- Each output assumption chooses an input of the same judgment. Repeated
indices express logical contraction; omitted inputs express weakening. -/
structure Wiring {T : Presentation.{j, r}} (Γ Δ : Logic.Context T) where
  /-- Select a source position for each requested output. -/
  index : Fin Δ.length → Fin Γ.length
  /-- Every selected source carries the judgment required at its output. -/
  agrees : ∀ i, Γ.claim (index i) = Δ.claim i

namespace Wiring

variable {T : Presentation.{j, r}}

/-- Use each input position exactly once, in order. -/
def identity (Γ : Logic.Context T) : Wiring Γ Γ := ⟨id, fun _ => rfl⟩

/-- Keep the input at position `i` as the sole output. -/
def select (Γ : Logic.Context T) (i : Fin Γ.length) :
    Wiring Γ (Logic.Context.singleton (Γ.claim i)) := ⟨fun _ => i, fun _ => rfl⟩

/-- Forget all inputs and return the empty context. -/
def discard (Γ : Logic.Context T) : Wiring Γ (Logic.Context.empty T) :=
  ⟨Fin.elim0, fun i => Fin.elim0 i⟩

/-- Keep the first context of a concatenation. -/
def left (Γ Δ : Logic.Context T) : Wiring (Context.append Γ Δ) Γ :=
  ⟨Fin.castAdd Δ.length, Context.append_left Γ Δ⟩

/-- Keep the second context of a concatenation. -/
def right (Γ Δ : Logic.Context T) : Wiring (Context.append Γ Δ) Δ :=
  ⟨Fin.natAdd Γ.length, Context.append_right Γ Δ⟩

end Wiring

/-- Raw diagram expressions. `tuple` shares a logical context among its
outputs. `tensor` instead supplies disjoint input blocks to its two operands. -/
inductive Diagram (T : Presentation.{j, r}) : Logic.Context T → Logic.Context T →
    Type (max j r) where
  /-- Pass every position of a context through unchanged. -/
  | identity (Γ) : Diagram T Γ Γ
  /-- Draw one inference rule from its premises to its single conclusion. -/
  | generator (rule : T.Rule) :
      Diagram T (T.ruleContext rule) (Logic.Context.singleton (T.conclusion rule))
  /-- Route the inputs by a judgment-preserving choice of positions. -/
  | wiring {Γ Δ} : Wiring Γ Δ → Diagram T Γ Δ
  /-- Connect the outputs of the first diagram to the inputs of the second. -/
  | seq {Γ Δ Θ} : Diagram T Γ Δ → Diagram T Δ Θ → Diagram T Γ Θ
  /-- Place two diagrams side by side and concatenate their contexts. -/
  | tensor {Γ Δ Γ' Δ'} : Diagram T Γ Δ → Diagram T Γ' Δ' →
      Diagram T (Context.append Γ Γ') (Context.append Δ Δ')
  /-- Assemble one single-output diagram per requested position over shared inputs. -/
  | tuple {Γ Δ} : (∀ i, Diagram T Γ (Logic.Context.singleton (Δ.claim i))) →
      Diagram T Γ Δ

end Foundation.Logic.Polygraph
