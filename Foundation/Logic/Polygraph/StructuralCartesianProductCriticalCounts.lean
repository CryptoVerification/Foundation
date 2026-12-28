module

public import Foundation.Logic.Polygraph.StructuralCartesianProductTriangleCoherence

/-!
# Counting uses of critical projection diagrams

Count only uses of the two new projection critical generator families.
All payload sizes, groupoid constructors, old generators and checker costs
are excluded. This is not a total certificate complexity claim.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.ProductCritical
variable {Atom : Type}

def Generator.productCount {a b : Shape Atom} : {p q : Wire a b} → {first second : ProofTrack p q} →
    Generator first second → Nat
  | _, _, _, _, .existing _ => 0
  | _, _, _, _, .fst _ | _, _, _, _, .snd _ => 1
  | _, _, _, _, .placed _ child => child.productCount

def productCount {a b : Shape Atom} : {p q : Wire a b} → {first second : ProofTrack p q} →
    Cell first second → Nat
  | _, _, _, _, .generator g => g.productCount
  | _, _, _, _, .symm child | _, _, _, _, .inverse child => productCount child
  | _, _, _, _, .trans first second | _, _, _, _, .comp first second =>
    productCount first + productCount second
  | _, _, _, _, _ => 0

theorem embed_productCount {a b : Shape Atom} {p q : Wire a b} {first second : ProofTrack p q}
    (cell : CategoryCritical.Cell first second) : productCount (embed cell) = 0 := by
  induction cell <;> simp_all only [embed, productCount, Generator.productCount, Nat.add_zero]

theorem whisker_productCount {a b c d : Shape Atom} (place : Placement a b c d) {p q : Wire a b}
    {first second : ProofTrack p q} (cell : Cell first second) : productCount (whisker place cell) =
      productCount cell := by
  induction cell with
  | symm _ ih | inverse _ ih => exact ih
  | trans _ _ one two | comp _ _ one two => exact congrArg₂ Nat.add one two
  | _ => rfl

theorem etaNatural_productCount {a b c : Shape Atom} {p q : Wire a (.pair b c)}
    (path : ProofTrack p q) :
    productCount (PresentedObservation.etaNatural PresentedObservation.product path) = 0 := by
  induction path with
  | refl => rfl
  | step => exact embed_productCount _
  | comp one two ih₁ ih₂ =>
      simp only [PresentedObservation.etaNatural, productCount, ih₁, ih₂, Nat.add_zero]
  | inv child ih =>
      simp only [PresentedObservation.etaNatural, FourNaturality.invertSquare,
        FourNaturality.cancelPrefix,
        FourNaturality.undoInversePrefix, FourNaturality.undoLeft, FourNaturality.undoRight,
        productCount, ih, Nat.add_zero]

theorem cancelProofSuffix_productCount {a b : Shape Atom} {p q r : Wire a b}
    {first second : ProofTrack p q}
    (suffix : ProofTrack q r) (square : Cell (.comp first suffix) (.comp second suffix)) :
    productCount (cancelProofSuffix suffix square) = productCount square := by
  simp only [cancelProofSuffix, productCount, Nat.add_zero, Nat.zero_add]

theorem reflection_productCount {a b c : Shape Atom} {p q : Wire a (.pair b c)}
    (first second : ProofTrack p q)
    (left : Cell (ProductTracks.firstProjection first) (ProductTracks.firstProjection second))
    (right : Cell (ProductTracks.secondProjection first) (ProductTracks.secondProjection second)) :
    productCount (PresentedObservation.reflect PresentedObservation.product
      first second left right) =
      productCount left + productCount right := by
  simp only [PresentedObservation.reflect, PresentedObservation.tensorCells,
    PresentedObservation.product, FourNaturality.cancelPrefix, FourNaturality.undoInversePrefix,
    productCount, Nat.add_zero, Nat.zero_add]
  erw [etaNatural_productCount first, etaNatural_productCount second,
    embed_productCount, embed_productCount, whisker_productCount]
  simp only [productCount, Nat.add_zero, Nat.zero_add]
  erw [whisker_productCount, whisker_productCount]

theorem forkFstSquare_productCount {a b c : Shape Atom} (p : Wire a b) (q : Wire a c) :
    productCount (forkFstSquare p q) = 0 := by
  simp only [forkFstSquare, liftOld, productCount, embed_productCount, Nat.add_zero]

theorem forkSndSquare_productCount {a b c : Shape Atom} (p : Wire a b) (q : Wire a c) :
    productCount (forkSndSquare p q) = 0 := by
  simp only [forkSndSquare, liftOld, productCount, embed_productCount, Nat.add_zero, Nat.zero_add]
  exact embed_productCount _

theorem forkCell_productCount {a b c : Shape Atom} (p : Wire a b) (q : Wire a c) :
    productCount (forkCell p q) = 2 := by
  have left := (cancelProofSuffix_productCount (.step (.root (.betaFst p q)))
    (forkFstSquare p q)).trans (forkFstSquare_productCount p q)
  have right := (cancelProofSuffix_productCount (.step (.root (.betaSnd p q)))
    (forkSndSquare p q)).trans (forkSndSquare_productCount p q)
  unfold forkCell
  erw [reflection_productCount]
  exact congrArg₂ Nat.add (congrArg Nat.succ left) (congrArg Nat.succ right)

end Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.ProductCritical
