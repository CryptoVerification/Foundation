module

public import Foundation.Crypto.Logic.Polygraph.MixedCircuit

/-!
# Deciding syntactic equality of circuits with dependent ports

The auxiliary syntax forgets the typing of composition, but keeps the full
wire syntax and the actual box labels. No kernel or charge equality is used.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.CircuitSyntax
open Foundation.Logic.Polygraph.StructuralTransport
variable {Box Requirement Budget : Type} {signature : Signature Box Requirement Budget}

deriving instance DecidableEq for Shape
deriving instance DecidableEq for Wire

inductive Tree (Atom Box : Type) where
  | wire (w : Σ a b : Shape Atom, Wire a b)
  | box (i : Box)
  | seq (x y : Tree Atom Box)
  | tensor (x y : Tree Atom Box)
  deriving DecidableEq

def erase : {a b : Port signature} → Circuit signature a b → Tree signature.PortAtom Box
  | a, b, .wire w => .wire ⟨a, b, w⟩
  | _, _, .box i => .box i
  | _, _, .seq p q => .seq (erase p) (erase q)
  | _, _, .tensor p q => .tensor (erase p) (erase q)

abbrev Packed (signature : Signature Box Requirement Budget) :=
  Σ a b : Port signature, Circuit signature a b

def pack {a b} (p : Circuit signature a b) : Packed signature := ⟨a, b, p⟩

theorem erased_injective {a b c d} (p : Circuit signature a b) (q : Circuit signature c d)
    (eq : erase p = erase q) : pack p = pack q := by
  induction p generalizing c d with
  | wire w =>
    cases q <;> simp only [erase, Tree.wire.injEq, reduceCtorEq] at eq
    · cases eq; rfl
  | box i =>
    cases q <;> simp only [erase, Tree.box.injEq, reduceCtorEq] at eq
    cases eq; rfl
  | seq x y ih jh | tensor x y ih jh =>
    cases q <;> simp only [erase, Tree.seq.injEq, Tree.tensor.injEq, reduceCtorEq] at eq
    have hx := ih _ eq.1
    have hy := jh _ eq.2
    unfold pack at hx hy
    cases hx
    cases hy
    rfl

def decideBundle (signature : Signature Box Requirement Budget)
    [DecidableEq Box] [DecidableEq signature.PortAtom] : DecidableEq (Packed signature)
  | ⟨_, _, p⟩, ⟨_, _, q⟩ =>
    if h : erase p = erase q then isTrue (erased_injective p q h)
    else isFalse (fun e => h (congrArg (fun x : Packed signature => erase x.2.2) e))

def decideCircuit (signature : Signature Box Requirement Budget)
    [DecidableEq Box] [DecidableEq signature.PortAtom] (a b : Port signature) :
    DecidableEq (Circuit signature a b) := fun p q =>
  match decideBundle signature (pack p) (pack q) with
  | isTrue h => isTrue (by unfold pack at h; cases h; rfl)
  | isFalse h => isFalse (fun e => h (congrArg pack e))

end CryptoLogic.Polygraph.MixedCircuit.CircuitSyntax
