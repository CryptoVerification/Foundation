module

public import Foundation.Crypto.Logic.Polygraph.MixedCircuitWireNormalization
public import Foundation.Logic.Polygraph.ResearchStructuralCompletion

/-!
# Relative completion of mixed proof tracks

A fixed, component-constant choice of representatives with paths suffices.
The mixed rules only contribute their root squares. Pure-wire changes use
the eighteen-rule structural completion. No generator takes an arbitrary
pair of parallel proof tracks. Boundaries may grow with their parameters.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion
open Foundation.Logic.Polygraph
open Foundation.Logic.Polygraph.StructuralTransport
open CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements
open Foundation.Probability
variable {Box Requirement Budget Rule : Type} [DecidableEq Requirement]
variable {signature : Signature Box Requirement Budget} {original : Rule → Relator signature}
local infixr:70 " ⊙ " => Track.comp
local notation "SC" => Cartesian.Higher.StructuralCompletion.Generator

abbrev Walk (original : Rule → Relator signature) {a b} (p q : Circuit signature a b) :=
  RewriteTrack (relators := rules original) p q

structure Representatives (original : Rule → Relator signature) where
  target : ∀ {a b}, Circuit signature a b → Circuit signature a b
  path : ∀ {a b} (p : Circuit signature a b), Walk original p (target p)
  stable : ∀ {a b} {p q : Circuit signature a b}, Step (rules original) p q → target p = target q

variable (N : Representatives original)

omit [DecidableEq Requirement] in
theorem constantOn {a b} {p q : Circuit signature a b} (w : Walk original p q) :
    N.target p = N.target q := by
  induction w with
  | refl => rfl
  | step s => exact N.stable s
  | comp _ _ ih jh => exact ih.trans jh
  | inv _ ih => exact ih.symm

def via {a b} (u p : Circuit signature a b) (eq : N.target p = u) : Walk original p u :=
  eq ▸ N.path p

def purePath {a b} (w : Wiring signature a b) (t : TypedRouting.Layout a b)
    (eq : TypedRouting.normal w = t) :
    Walk original (.wire w) (.wire (Cartesian.reify t)) :=
  wireTrack (Cartesian.Higher.StructuralCompletion.normalAt t w eq)

def boxStep (i : Rule) : Step (rules original) (original i).left (original i).right :=
  .root (.rule (relators := rules original) (.inl i))

inductive Scheme : {a b : Port signature} → {p q : Circuit signature a b} →
    Walk original p q → Walk original p q → Type where
  | root (i : Rule) (u : Circuit signature (original i).inputs (original i).outputs)
      (e : N.target (original i).left = u) :
      Scheme (.step (boxStep i) ⊙ via N u _ ((N.stable (boxStep i)).symm.trans e))
        (via N u _ e)
  | structural {a b} {p q : Wiring signature a b} {x y : Cartesian.ProofTrack p q}
      (g : SC x y) : Scheme (wireTrack x) (wireTrack y)
  | wire {a b} (p : Wiring signature a b) (t : TypedRouting.Layout a b)
      (h : TypedRouting.normal p = t) (u : Circuit signature a b)
      (e : N.target (.wire p) = u) :
      Scheme (purePath (original := original) p t h ⊙
        via N u _ ((constantOn N (purePath p t h)).symm.trans e)) (via N u _ e)
  | context {a b c d} (place : Placement (signature := signature) a b c d)
      (p t : Circuit signature a b) (h : N.target p = t) (u : Circuit signature c d)
      (e : N.target (place.apply p) = u) :
      Scheme (place.track (via N t p h) ⊙
        via N u _ ((constantOn N (place.track (via N t p h))).symm.trans e)) (via N u _ e)

def base : HigherBasis (rules original) where
  Generator := Scheme N
  requirements := fun {_ _ _ _ p q} _ => RewriteTrack.support p ∪ RewriteTrack.support q
  covered := fun _ => ⟨Finset.subset_union_left, Finset.subset_union_right⟩

def presentation : HigherBasis (rules original) := contextualBasis (base N)

abbrev Comparison {a b} {p q : Circuit signature a b} (x y : Walk original p q) :=
  PresentedCell (presentation N) x y

def pureCell {a b} : {p q : Wiring signature a b} → {x y : Cartesian.ProofTrack p q} →
    Cartesian.Higher.StructuralCompletion.Cell x y → Comparison N (wireTrack x) (wireTrack y)
  | _, _, _, _, .refl _ => .refl _
  | _, _, _, _, .generator g => .generator (.root (.structural g))
  | _, _, _, _, .symm h => (pureCell h).symm
  | _, _, _, _, .trans h k => .trans (pureCell h) (pureCell k)
  | _, _, _, _, .comp h k => .comp (pureCell h) (pureCell k)
  | _, _, _, _, .inverse h => .inverse (pureCell h)
  | _, _, _, _, .assoc _ _ _ => .assoc _ _ _
  | _, _, _, _, .leftUnit _ => .leftUnit _
  | _, _, _, _, .rightUnit _ => .rightUnit _
  | _, _, _, _, .leftInv _ => .leftInv _
  | _, _, _, _, .rightInv _ => .rightInv _

def wireSquare {a b} {p q : Wiring signature a b} (s : Cartesian.Step p q)
    (u : Circuit signature a b) (e : N.target (.wire p) = u) :
    Comparison N (.step (wireStep s) ⊙ via N u _ ((N.stable (wireStep s)).symm.trans e))
      (via N u _ e) :=
  (Four.comp (.refl (.step (wireStep s))) (Four.generator (G := (presentation N).Generator)
    (.root (.wire q (TypedRouting.normal p)
      (Cartesian.Higher.StructuralCompletion.stepNormal s).symm u
        ((N.stable (wireStep s)).symm.trans e)))).symm).trans
    ((Four.assoc _ _ _).symm.trans
      ((Four.comp (pureCell N (Cartesian.Higher.StructuralCompletion.contractStep s _ rfl))
        (.refl _)).trans (.generator (.root (.wire p _ rfl u e)))))

def under {a b c d} (place : Placement (signature := signature) a b c d)
    {p q : Circuit signature a b} (s : Step (rules original) p q)
    (ih : Comparison N (.step s ⊙ via N (N.target p) q (N.stable s).symm) (N.path p))
    (u : Circuit signature c d) (e : N.target (place.apply p) = u) :
    Comparison N (.step (place.step s) ⊙ via N u _ ((N.stable (place.step s)).symm.trans e))
      (via N u _ e) :=
  (Four.comp (.refl (.step (place.step s))) (Four.generator (G := (presentation N).Generator)
    (.root (.context place q _ (N.stable s).symm u ((N.stable (place.step s)).symm.trans e)))).symm).trans
    ((Four.assoc _ _ _).symm.trans
      ((Four.comp (PresentedCell.whisker (basis := base N) place ih) (.refl _)).trans
        (.generator (.root (.context place p _ rfl u e)))))


def contractStep : {a b : Port signature} → {p q : Circuit signature a b} →
    (s : Step (rules original) p q) → (u : Circuit signature a b) → (e : N.target p = u) →
    Comparison N (.step s ⊙ via N u _ ((N.stable s).symm.trans e)) (via N u _ e)
  | _, _, _, _, .root (.rule (.inl i)), u, e => .generator (.root (.root i u e))
  | _, _, _, _, .root (.rule (.inr (.wire s))), u, e => wireSquare N s u e
  | _, _, _, _, .seqLeft s f, u, e => under N (.seqLeft f) s (contractStep s _ rfl) u e
  | _, _, _, _, .seqRight f s, u, e => under N (.seqRight f) s (contractStep s _ rfl) u e
  | _, _, _, _, .tensorLeft s f, u, e => under N (.tensorLeft f) s (contractStep s _ rfl) u e
  | _, _, _, _, .tensorRight f s, u, e => under N (.tensorRight f) s (contractStep s _ rfl) u e

def contract {a b} : {p q : Circuit signature a b} → (w : Walk original p q) →
    (u : Circuit signature a b) → (e : N.target p = u) →
    Comparison N (w ⊙ via N u _ ((constantOn N w).symm.trans e)) (via N u _ e)
  | _, _, .refl _, _, _ => .leftUnit _
  | _, _, .step s, u, e => contractStep N s u e
  | _, _, .comp x y, u, e =>
    (Four.assoc x y _).trans
      ((Four.comp (.refl x) (contract y u ((constantOn N x).symm.trans e))).trans
        (contract x u e))
  | _, _, .inv x, u, e =>
    (Four.comp (.refl (.inv x)) (contract x u ((constantOn N x).trans e)).symm).trans
      ((Four.assoc _ _ _).symm.trans
        ((Four.comp (.leftInv x) (.refl _)).trans (.leftUnit _)))

def factor {a b} {p q : Circuit signature a b} (w : Walk original p q) :
    Comparison N w (N.path p ⊙ .inv (via N (N.target p) q (constantOn N w).symm)) :=
  (Four.rightUnit w).symm.trans
    ((Four.comp (.refl w) (Four.rightInv (via N (N.target p) q (constantOn N w).symm)).symm).trans
      ((Four.assoc _ _ _).symm.trans (Four.comp (contract N w _ rfl) (.refl _))))

def compare {a b} {p q : Circuit signature a b} (x y : Walk original p q) :
    Comparison N x y := (factor N x).trans (factor N y).symm

/-- Codes name schematic forms, not their instances or boundary sizes. -/
def Scheme.code : {a b : Port signature} → {p q : Circuit signature a b} →
    {x y : Walk original p q} → Scheme N x y → Rule ⊕ Fin 27
  | _, _, _, _, _, _, .root i _ _ => .inl i
  | _, _, _, _, _, _, .structural g => .inr (Fin.castAdd 5 g.code)
  | _, _, _, _, _, _, .wire .. => .inr 22
  | _, _, _, _, _, _, .context (.seqLeft _) .. => .inr 23
  | _, _, _, _, _, _, .context (.seqRight _) .. => .inr 24
  | _, _, _, _, _, _, .context (.tensorLeft _) .. => .inr 25
  | _, _, _, _, _, _, .context (.tensorRight _) .. => .inr 26

def code : {a b : Port signature} → {p q : Circuit signature a b} →
    {x y : Walk original p q} → ContextualGenerator (base N) x y → Rule ⊕ Fin 27
  | _, _, _, _, _, _, .root g => Scheme.code N g
  | _, _, _, _, _, _, .placed _ g => code g

def connected (original : Rule → Relator signature) (a b : Port signature) :
    Setoid (Circuit signature a b) where
  r p q := Nonempty (Walk original p q)
  iseqv := ⟨fun p => ⟨.refl p⟩, fun ⟨x⟩ => ⟨.inv x⟩,
    fun ⟨x⟩ ⟨y⟩ => ⟨.comp x y⟩⟩

/-- Existence only. This does not decide reachability or compute a program. -/
noncomputable def byChoice (original : Rule → Relator signature) :
    Representatives original where
  target := fun {a b} p => (Quotient.mk (connected original a b) p).out
  path := by
    intro a b p
    let c := Quotient.mk (connected original a b) p
    have h : Nonempty (Walk original p c.out) := Quotient.exact c.out_eq.symm
    exact Classical.choice h
  stable := by
    intro a b p q s
    exact congrArg Quotient.out (Quotient.sound (s := connected original a b)
      (a := p) (b := q) ⟨.step s⟩)


/-- A computable specialization. Supply one terminating expansion per box,
then check only the original rule endpoints. -/
structure Expansion (original : Rule → Relator signature) where
  image : ∀ i, Circuit signature (signature.inputs i) (signature.outputs i)
  expand : ∀ i, Walk original (.box i) (image i)

namespace Expansion
variable (E : Expansion original)

def output : {a b : Port signature} → Circuit signature a b → Circuit signature a b
  | _, _, .wire p => .wire (Cartesian.reify (TypedRouting.normal p))
  | _, _, .box i => E.image i
  | _, _, .seq p q => .seq (output p) (output q)
  | _, _, .tensor p q => .tensor (output p) (output q)

def routeTo : {a b : Port signature} → (p : Circuit signature a b) → Walk original p (output E p)
  | _, _, .wire p => normalize p
  | _, _, .box i => E.expand i
  | _, _, .seq p q =>
    (Placement.seqLeft q).track (routeTo p) ⊙ (Placement.seqRight (output E p)).track (routeTo q)
  | _, _, .tensor p q =>
    (Placement.tensorLeft q).track (routeTo p) ⊙
      (Placement.tensorRight (output E p)).track (routeTo q)

def build (root : ∀ i, output E (original i).left = output E (original i).right) :
    Representatives original where
  target := output E
  path := routeTo E
  stable := by
    intro a b p q s
    induction s with
    | root r =>
      cases r with
      | rule label =>
        cases label with
        | inl i => exact root i
        | inr r => cases r with
          | wire w => exact WirePass.wire_step_output w
    | seqLeft _ _ ih | seqRight _ _ ih | tensorLeft _ _ ih | tensorRight _ _ ih =>
      simp only [output, ih]

end Expansion

/-- The guard set includes all normalization detours. Endpoint guards alone
do not justify changing a stateful implementation. -/
theorem repaired_joint {State Context : Type} {old updated : Requirement → Prop}
    {Value : signature.PortAtom → Type} (model : CheckedModel original updated Value State)
    {a b} {p q : Circuit signature a b} (x y : Walk original p q) (changed : Finset Requirement)
    (cached : Holds old (PresentedCell.support (compare N x y)))
    (unchanged : ∀ label ∉ changed, old label → updated label)
    (rechecked : Holds updated (fresh (PresentedCell.support (compare N x y)) changed))
    (law : PMF (Context × (State × Bundle Value a))) :
    ∃ left : Holds updated p.needs, ∃ right : Holds updated q.needs,
      law.bind (fun past => (evaluate model.base p left past.2.1 past.2.2).map
        (fun next => (past, next))) =
      law.bind (fun past => (evaluate model.base q right past.2.1 past.2.2).map
        (fun next => (past, next))) :=
  cell_repaired_joint (checked model) (compare N x y) changed cached unchanged rechecked law

end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.MixedCompletion
