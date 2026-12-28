module

public import Foundation.Logic.Polygraph.StructuralCartesianOneHole
public import Foundation.Logic.Polygraph.StructuralCartesianTrackNaturality

/-!
# A path calculus for tensor products

Derived tensor path calculus. Separated one-step exchanges generate the
exchange of arbitrary finite tracks, including formal proof inverses. No new
higher generator or normalization square is introduced.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.ProductTracks
variable {Atom : Type}

abbrev Cell {a b : Shape Atom} {p q : Wire a b} (first second : ProofTrack p q) :=
  Homotopy first second

def exchangeStep {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    (first : Step p p') (second : ProofTrack q q') :
    Cell (.comp (.step (.tensorLeft first q)) (tensorRightTrack p' second))
      (.comp (tensorRightTrack p second) (.step (.tensorLeft first q'))) :=
  (FourNaturality.natural _ _ (fun e => Step.tensorRight p e) (fun e => Step.tensorRight p' e)
    (fun w => Track.step (Step.tensorLeft first w))
    (fun e => (Four.generator (Generator.tensorExchange first e)).symm) second).symm

def exchange {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    (first : ProofTrack p p') (second : ProofTrack q q') :
    Cell (.comp (tensorLeftTrack q first) (tensorRightTrack p' second))
      (.comp (tensorRightTrack p second) (tensorLeftTrack q' first)) :=
  FourNaturality.natural _ _ (fun e => Step.tensorLeft e q) (fun e => Step.tensorLeft e q')
    (fun w => tensorRightTrack w second) (fun e => exchangeStep e second) first

theorem exchangeStep_generatorCount {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    (first : Step p p') (second : ProofTrack q q') :
    Homotopy.generatorCount (exchangeStep first second) = stepCount second := by
  unfold exchangeStep
  induction second with
  | refl => rfl
  | step => rfl
  | comp one two ih₁ ih₂ =>
      simp only [FourNaturality.natural, Homotopy.generatorCount, stepCount,
        Nat.zero_add, Nat.add_zero]
      erw [ih₁, ih₂]
      exact Nat.add_comm _ _
  | inv child ih =>
      exact (Homotopy.invertSquare_generatorCount _ _ _ _ _).trans ih

theorem exchange_generatorCount {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    (first : ProofTrack p p') (second : ProofTrack q q') :
    Homotopy.generatorCount (exchange first second) = stepCount first * stepCount second := by
  unfold exchange
  induction first with
  | refl => simp only [FourNaturality.natural, Homotopy.generatorCount, stepCount,
    Nat.zero_mul, Nat.add_zero]
  | step change => simpa only [FourNaturality.natural, stepCount, Nat.one_mul]
    using! exchangeStep_generatorCount change second
  | comp one two ih₁ ih₂ =>
      simp only [FourNaturality.natural, Homotopy.generatorCount, stepCount, Nat.add_mul,
        Nat.zero_add, Nat.add_zero]
      erw [ih₁, ih₂]
      exact Nat.add_comm _ _
  | inv child ih =>
      exact (Homotopy.invertSquare_generatorCount _ _ _ _ _).trans ih

def tensor {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    (first : ProofTrack p p') (second : ProofTrack q q') :
      ProofTrack (.tensor p q) (.tensor p' q') :=
  .comp (tensorLeftTrack q first) (tensorRightTrack p' second)

def tensorCells {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    {one one' : ProofTrack p p'} {two two' : ProofTrack q q'}
    (first : Cell one one') (second : Cell two two') : Cell (tensor one two) (tensor one' two') :=
  .comp (first.whisker (.tensorLeft q)) (second.whisker (.tensorRight p'))

def tensorComp {a b c d : Shape Atom} {p p' p'' : Wire a b} {q q' q'' : Wire c d}
    (one : ProofTrack p p') (two : ProofTrack p' p'')
    (three : ProofTrack q q') (four : ProofTrack q' q'') :
    Cell (tensor (.comp one two) (.comp three four)) (.comp (tensor one three) (tensor two four)) :=
  FourNaturality.interchange (tensorLeftTrack q one) (tensorLeftTrack q two)
    (tensorRightTrack p'' three)
    (tensorRightTrack p' three) (tensorLeftTrack q' two) (tensorRightTrack p'' four)
      (exchange two three)

def tensorInverse {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    (first : ProofTrack p p') (second : ProofTrack q q') :
    Cell (tensor (.inv first) (.inv second)) (.inv (tensor first second)) :=
  (exchange (.inv first) (.inv second)).trans (FourNaturality.inverseComp _ _).symm

def firstProjection {a b c : Shape Atom} {p q : Wire a (.pair b c)} (path : ProofTrack p q) :=
  seqLeftTrack (fst b c) path

def secondProjection {a b c : Shape Atom} {p q : Wire a (.pair b c)} (path : ProofTrack p q) :=
  seqLeftTrack (snd b c) path

def diagonal {a b c : Shape Atom} {p q : Wire a (.pair b c)} (path : ProofTrack p q) :=
  FourPathNaturality.replace (fun w : Wire a (.pair b c) =>
    Wire.tensor (.seq w (fst b c)) (.seq w (snd b c)))
    (fun e => tensor (.step (.seqLeft e (fst b c))) (.step (.seqLeft e (snd b c)))) path

def diagonalSplit {a b c : Shape Atom} : {p q : Wire a (.pair b c)} → (path : ProofTrack p q) →
    Cell (diagonal path) (tensor (firstProjection path) (secondProjection path))
  | _, _, .refl _ => (Four.leftUnit _).symm
  | _, _, .step _ => .refl _
  | _, _, .comp one two =>
      (Four.comp (diagonalSplit one) (diagonalSplit two)).trans
        (tensorComp (firstProjection one) (firstProjection two)
        (secondProjection one) (secondProjection two)).symm
  | _, _, .inv child =>
      (Four.inverse (diagonalSplit child)).trans (tensorInverse (firstProjection child)
        (secondProjection child)).symm

def etaEdge {a b c : Shape Atom} {p q : Wire a (.pair b c)} (change : Step p q) :
    Cell ((Variation.eta a b c).left.change change)
      (seqRightTrack (.copy a) (diagonal (.step change))) :=
  (Four.leftUnit _).trans
    ((tensorCells
      ((CategoryCritical.Context.seqLeft .hole (fst b c)).changeCell change)
      ((CategoryCritical.Context.seqLeft .hole (snd b c)).changeCell change)).whisker
        (.seqRight (.copy a)))

def etaSplit {a b c : Shape Atom} {p q : Wire a (.pair b c)} (path : ProofTrack p q) :
    Cell ((Variation.eta a b c).left.track path)
      (seqRightTrack (.copy a) (tensor (firstProjection path) (secondProjection path))) := by
  have trim := FourPathNaturality.replaceCell (Variation.eta a b c).left.apply
    (fun e => (Variation.eta a b c).left.change e)
    (fun e => seqRightTrack (.copy a) (diagonal (.step e))) (fun e => etaEdge e) path
  have mapped : FourPathNaturality.replace (Variation.eta a b c).left.apply
      (fun e => seqRightTrack (.copy a) (diagonal (.step e))) path =
      seqRightTrack (.copy a) (diagonal path) := (FourPathNaturality.map_replace
        (fun w : Wire a (.pair b c) => Wire.tensor (.seq w (fst b c)) (.seq w (snd b c)))
        (fun e => tensor (.step (.seqLeft e (fst b c))) (.step (.seqLeft e (snd b c))))
        (fun w => Wire.seq (.copy a) w) (fun e => Step.seqRight (.copy a) e) path).symm
  exact (mapped ▸ trim).trans ((diagonalSplit path).whisker (.seqRight (.copy a)))

/-- Comparison by product observations, derived using eta naturality and
separated exchanges. The hypotheses concern actual proof paths after fst/snd,
not equality of denotations or an arbitrary whole-path generator. -/
def reflect {a b c : Shape Atom} {p q : Wire a (.pair b c)} (first second : ProofTrack p q)
    (left : Cell (firstProjection first) (firstProjection second))
    (right : Cell (secondProjection first) (secondProjection second)) : Cell first second := by
  have observed : Cell ((Variation.eta a b c).left.track first)
    ((Variation.eta a b c).left.track second) :=
    (etaSplit first).trans
      (((tensorCells left right).whisker (.seqRight (.copy a))).trans (etaSplit second).symm)
  have naturalFirst := argumentTrack (Variation.eta a b c) first
  have naturalSecond := argumentTrack (Variation.eta a b c) second
  simp only [Variation.right, Template.hole_track] at naturalFirst naturalSecond
  have square : Cell (.comp (.step (.root (.eta p))) first)
    (.comp (.step (.root (.eta p))) second) :=
    naturalFirst.symm.trans
      ((Four.comp observed (.refl _)).trans naturalSecond)
  exact FourNaturality.cancelPrefix (.step (.root (.eta p))) square

theorem comparable_iff_projections {a b c : Shape Atom} {p q : Wire a (.pair b c)}
    (first second : ProofTrack p q) : Nonempty (Cell first second) ↔
      Nonempty (Cell (firstProjection first) (firstProjection second)) ∧
      Nonempty (Cell (secondProjection first) (secondProjection second)) :=
  ⟨fun ⟨cell⟩ => ⟨⟨cell.whisker (.seqLeft (fst b c))⟩, ⟨cell.whisker (.seqLeft (snd b c))⟩⟩,
    fun ⟨⟨left⟩, ⟨right⟩⟩ => ⟨reflect first second left right⟩⟩

end Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.ProductTracks
