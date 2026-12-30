module

public import Foundation.Crypto.Logic.Polygraph.ResearchMixedRepresentatives

/-!
# Computing a mixed comparison without enumerating the original catalogue

Extract only the labels used by the two input tracks. Saturate the finite
ground problem, then transport each generated square back to the original
signature. The presentation is fixed before the tracks are supplied. Its
instances are indexed by finite label lists. Boundary lengths are unbounded.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput
open Foundation.Logic.Polygraph
variable {Box Req Budget Rule : Type} {s : Signature Box Req Budget}
variable {r : Rule → Relator s} {a b : Port s} {p q : Circuit s a b}

abbrev restrict (r : Rule → Relator s) (ids : List Rule) (i : {x // x ∈ ids}) := r i.val

def labelsStep : {a b : Port s} → {p q : Circuit s a b} → Step (rules r) p q → List Rule
  | _, _, _, _, .root (.rule i) => Sum.elim (fun j => [j]) (fun _ => []) i
  | _, _, _, _, .seqLeft u _ | _, _, _, _, .seqRight _ u
  | _, _, _, _, .tensorLeft u _ | _, _, _, _, .tensorRight _ u => labelsStep u

def labels {a b : Port s} : {p q : Circuit s a b} → Walk r p q → List Rule
  | _, _, .refl _ => []
  | _, _, .step u => labelsStep u
  | _, _, .comp x y => labels x ++ labels y
  | _, _, .inv x => labels x

variable (ids : List Rule)

def narrowStep : {a b : Port s} → {p q : Circuit s a b} → (u : Step (rules r) p q) →
    labelsStep u ⊆ ids → Step (rules (restrict r ids)) p q
  | _, _, _, _, .root (.rule (.inl i)), h =>
    .root (.rule (relators := rules (restrict r ids)) (.inl ⟨i, h (List.mem_singleton_self i)⟩))
  | _, _, _, _, .root (.rule (.inr i)), _ =>
    .root (.rule (relators := rules (restrict r ids)) (.inr i))
  | _, _, _, _, .seqLeft u f, h => .seqLeft (narrowStep u h) f
  | _, _, _, _, .seqRight f u, h => .seqRight f (narrowStep u h)
  | _, _, _, _, .tensorLeft u f, h => .tensorLeft (narrowStep u h) f
  | _, _, _, _, .tensorRight f u, h => .tensorRight f (narrowStep u h)

def widenStep : {a b : Port s} → {p q : Circuit s a b} →
    Step (rules (restrict r ids)) p q → Step (rules r) p q
  | _, _, _, _, .root (.rule (.inl i)) => .root (.rule (relators := rules r) (.inl i.val))
  | _, _, _, _, .root (.rule (.inr i)) => .root (.rule (relators := rules r) (.inr i))
  | _, _, _, _, .seqLeft u f => .seqLeft (widenStep u) f
  | _, _, _, _, .seqRight f u => .seqRight f (widenStep u)
  | _, _, _, _, .tensorLeft u f => .tensorLeft (widenStep u) f
  | _, _, _, _, .tensorRight f u => .tensorRight f (widenStep u)

theorem step_roundtrip (u : Step (rules r) p q) (h : labelsStep u ⊆ ids) :
    widenStep ids (narrowStep ids u h) = u := by
  induction u with
  | root v => cases v with
    | rule i => cases i <;> rfl
  | seqLeft u f ih => exact congrArg (fun z => Step.seqLeft z f) (ih h)
  | seqRight f u ih => exact congrArg (Step.seqRight f) (ih h)
  | tensorLeft u f ih => exact congrArg (fun z => Step.tensorLeft z f) (ih h)
  | tensorRight f u ih => exact congrArg (Step.tensorRight f) (ih h)

def narrow {a b} : {p q : Circuit s a b} → (x : Walk r p q) →
    labels x ⊆ ids → Walk (restrict r ids) p q
  | _, _, .refl p, _ => .refl p
  | _, _, .step u, h => .step (narrowStep ids u h)
  | _, _, .comp x y, h => .comp
      (narrow x (fun _ h' => h (List.mem_append_left _ h')))
      (narrow y (fun _ h' => h (List.mem_append_right _ h')))
  | _, _, .inv x, h => .inv (narrow x h)

def widen (x : Walk (restrict r ids) p q) : Walk r p q :=
  x.map id (fun u => widenStep ids u)

theorem roundtrip (x : Walk r p q) (h : labels x ⊆ ids) :
    widen ids (narrow ids x h) = x := by
  induction x with
  | refl => rfl
  | step s => exact congrArg Track.step (step_roundtrip ids s h)
  | comp x y ih jh =>
    exact congrArg₂ Track.comp (ih (fun _ h' => h (List.mem_append_left _ h')))
      (jh (fun _ h' => h (List.mem_append_right _ h')))
  | inv x ih => exact congrArg Track.inv (ih h)

variable [DecidableEq Box] [DecidableEq s.PortAtom]

def localReps (r : Rule → Relator s) : Representatives (restrict r ids) :=
  Ground.fromList (restrict r ids) ids.attach (List.mem_attach ids)

variable [DecidableEq Req]

inductive Generator (r : Rule → Relator s) : {a b : Port s} → {p q : Circuit s a b} →
    Walk r p q → Walk r p q → Type where
  | localSquare (pool : List Rule) {a b} {p q : Circuit s a b}
      {x y : Walk (restrict r pool) p q}
      (g : (presentation (localReps pool r)).Generator x y) :
      Generator r (widen pool x) (widen pool y)

def basis (r : Rule → Relator s) : HigherBasis (rules r) where
  Generator := Generator r
  requirements := fun {_ _ _ _ x y} _ => RewriteTrack.support x ∪ RewriteTrack.support y
  covered := fun _ => ⟨Finset.subset_union_left, Finset.subset_union_right⟩

def lift {a b : Port s} : {p q : Circuit s a b} →
    {x y : Walk (restrict r ids) p q} →
    Comparison (localReps ids r) x y → PresentedCell (basis r) (widen ids x) (widen ids y)
  | _, _, _, _, .refl _ => .refl _
  | _, _, _, _, .generator g => .generator (.localSquare ids g)
  | _, _, _, _, .symm c => .symm (lift c)
  | _, _, _, _, .trans c d => .trans (lift c) (lift d)
  | _, _, _, _, .comp c d => .comp (lift c) (lift d)
  | _, _, _, _, .inverse c => .inverse (lift c)
  | _, _, _, _, .assoc _ _ _ => .assoc _ _ _
  | _, _, _, _, .leftUnit _ => .leftUnit _
  | _, _, _, _, .rightUnit _ => .rightUnit _
  | _, _, _, _, .leftInv _ => .leftInv _
  | _, _, _, _, .rightInv _ => .rightInv _

def generate (x y : Walk r p q) : PresentedCell (basis r) x y := by
  let pool := labels x ++ labels y
  have hx : labels x ⊆ pool := fun _ h => List.mem_append_left _ h
  have hy : labels y ⊆ pool := fun _ h => List.mem_append_right _ h
  let cert := lift pool (MixedCompletion.compare (localReps pool r)
    (narrow pool x hx) (narrow pool y hy))
  exact (roundtrip pool x hx) ▸ (roundtrip pool y hy) ▸ cert

end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion.FiniteInput
