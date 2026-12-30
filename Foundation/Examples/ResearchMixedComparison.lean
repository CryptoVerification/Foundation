module

public import Foundation.Crypto.Logic.Polygraph.ResearchMixedCompletion

meta import Foundation.Crypto.Logic.Polygraph.ResearchMixedCompletion

/-!
# An executable mixed comparison

A guarded expansion replaces a box by another box followed by a wire.
The kernel carried by the two box names may update shared state.
-/

@[expose] public section

namespace Foundation.Examples.ResearchMixedComparison
open Foundation.Logic.Polygraph.StructuralTransport
open CryptoLogic.Polygraph.MixedCircuit
open Stateful.WiringUnion
open Stateful.WiringUnion.MixedCompletion

def sig : Signature Bool Bool Unit where
  PortAtom := Unit
  inputs _ := .atom ()
  outputs _ := .atom ()
  needs _ := {false}
  charges _ := {()}

abbrev port : Port sig := .atom ()
def ident : Wiring sig port port := .identity port

def catalog (_ : Unit) : Relator sig where
  inputs := port
  outputs := port
  left := .box true
  right := .seq (.box false) (.wire ident)
  extra := {true}
  balanced := by simp [Circuit.charges, sig]

def expansion : Expansion catalog where
  image
    | true => (catalog ()).right
    | false => .box false
  expand
    | true => .step (boxStep ())
    | false => .refl _

def reps : Representatives catalog := expansion.build (fun _ => rfl)

def s : Step (rules catalog) (.box true) (catalog ()).right := boxStep ()
def t : Step (rules catalog) (.wire (.seq ident ident)) (.wire ident) :=
  wireStep (.root (.leftId ident))

def first : Walk catalog (.seq (.box true) (.wire (.seq ident ident)))
    (.seq (catalog ()).right (.wire ident)) :=
  .comp (.step (.seqLeft s _)) (.step (.seqRight _ t))

def second : Walk catalog (.seq (.box true) (.wire (.seq ident ident)))
    (.seq (catalog ()).right (.wire ident)) :=
  .comp (.step (.seqRight _ t)) (.step (.seqLeft s _))

def certificate : Comparison reps first second := MixedCompletion.compare reps first second

theorem includes_extra : true ∈ PresentedCell.support certificate :=
  (PresentedCell.boundaries certificate).1 (by
    simp [first, s, boxStep, RewriteTrack.support, Step.support, Primitive.support,
      rules, Relator.support, catalog])

noncomputable def model {State : Type} (kernel : State → Bool → PMF (State × Bool)) :
    Stateful.CheckedModel catalog (fun _ => True) (fun _ => Bool) State where
  base := ⟨fun _ _ => kernel⟩
  localSound := by
    intro label valid state input
    change kernel state input =
      (kernel state input).bind (fun z => PMF.pure (z.1, z.2))
    exact (PMF.bind_pure _).symm

/-- info: 114 -/
#guard_msgs in
#eval PresentedCell.constructorCount certificate

end Foundation.Examples.ResearchMixedComparison
