module

public import Foundation.Crypto.Logic.Polygraph.GameMetric
public import Foundation.Crypto.Logic.Polygraph.GameTensor
public import Foundation.Crypto.Logic.Polygraph.GeneralCorrelatedGameFrames

/-!
# Independent products and retained contexts for games

Independent products and retained correlated registers have different
domains. In the correlated case the joint law must be preserved by every
map. This obligation is stable under identity and composition.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.Experiment

open Foundation.Probability CategoryTheory MonoidalCategory
open scoped ENNReal
noncomputable section

namespace GameCoherence

variable {W X Y Z : Observed.{0}}

theorem represented (f : X ⟶ Y) : ∃ p : Path X Y, p.arrow = f := by
  obtain ⟨p, hp, lp⟩ := f.realized
  exact ⟨p, Arrow.ext hp lp⟩

/-- Pasting two independent changes adds at most their two errors. The
arrows need not have the same loss for this metric estimate. -/
theorem edist_tensor (f f' : W ⟶ X) (g g' : Y ⟶ Z) :
    edist (f ⊗ₘ g) (f' ⊗ₘ g') ≤ edist f f' + edist g g' := by
  obtain ⟨p, rfl⟩ := represented f
  obtain ⟨p', rfl⟩ := represented f'
  obtain ⟨q, rfl⟩ := represented g
  obtain ⟨q', rfl⟩ := represented g'
  rw [← parallel_arrow, ← parallel_arrow, Path.parallel, Path.parallel,
    Path.arrow_seq, Path.arrow_seq]
  exact (edist_comp _ _ _ _).trans_eq
    (congrArg₂ (· + ·) (general_left_discrepancy p p' Y) (general_right_discrepancy q q' X))

end GameCoherence

namespace CorrelatedGameFrames

open GameCoherence

/-- The chosen coupling to a retained register belongs to the object. -/
structure Framed (C : Type) where
  game : Observed.{0}
  frame : Frame game C

namespace Framed

variable {C : Type} {X Y Z : Framed C}

def keep (f : X.game ⟶ Y.game) : Kernel (X.game.Outcome × C) (Y.game.Outcome × C) :=
  fun s => (f.kernel s.1).map (fun y => (y, s.2))

theorem keep_id (X : Framed C) : keep (X := X) (Y := X) (𝟙 X.game) = Kernel.det id := by
  funext s
  exact PMF.pure_map _ _

theorem keep_comp (f : X.game ⟶ Y.game) (g : Y.game ⟶ Z.game) :
    keep (X := X) (Y := Z) (f ≫ g) =
      Kernel.seq (keep (X := X) (Y := Y) f) (keep (X := Y) (Y := Z) g) := by
  funext s
  change ((f.kernel s.1).bind g.kernel).map (fun z => (z, s.2)) = _
  simp only [Kernel.seq, keep, PMF.map_bind, PMF.bind_map, Function.comp_def]

structure Hom (X Y : Framed C) where
  base : X.game ⟶ Y.game
  preserve : X.frame.law.bind (keep (X := X) (Y := Y) base) = Y.frame.law

theorem Hom.ext {f g : Hom X Y} (h : f.base = g.base) : f = g := by
  cases f; cases g
  cases h
  rfl

instance category (C : Type) : Category (Framed C) where
  Hom := Hom
  id X := ⟨𝟙 X.game, by rw [keep_id]; exact PMF.bind_pure _⟩
  comp {X Y Z} f g := ⟨f.base ≫ g.base, by
    rw [keep_comp (X := X) (Y := Y) (Z := Z)]
    unfold Kernel.seq
    rw [← PMF.bind_bind, f.preserve, g.preserve]⟩
  id_comp f := Hom.ext (Category.id_comp f.base)
  comp_id f := Hom.ext (Category.comp_id f.base)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)

def forget (C : Type) : Framed C ⥤ Observed.{0} where
  obj X := X.game
  map := Hom.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The original compatibility condition is exactly the lifting obligation. -/
theorem lifts_iff (X Y : Framed C) (p : GameCoherence.Path X.game Y.game) :
    (∃ f : X ⟶ Y, (forget C).map f = p.arrow) ↔ Compatible X.frame Y.frame p := by
  constructor
  · rintro ⟨f, hf⟩
    change X.frame.law.bind (keep (X := X) (Y := Y) p.arrow) = _
    rw [← hf]
    exact f.preserve
  · exact fun h => ⟨⟨p.arrow, h⟩, rfl⟩

def applyFrame (test : C → Prop) (f : X ⟶ Y) :
    X.frame.observed test ⟶ Y.frame.observed test where
  kernel := keep (X := X) (Y := Y) f.base
  loss := f.base.loss
  realized := by
    obtain ⟨p, hp⟩ := represented f.base
    have h : Compatible X.frame Y.frame p := (lifts_iff X Y p).mp ⟨f, hp.symm⟩
    refine ⟨lift X.frame Y.frame test p h, ?_, ?_⟩
    · exact congrArg (keep (X := X) (Y := Y)) hp
    · exact congrArg GameCoherence.Arrow.loss hp

def observe (test : C → Prop) : Framed C ⥤ Observed.{0} where
  obj X := X.frame.observed test
  map := applyFrame test
  map_id X := GameCoherence.Arrow.ext (keep_id X) rfl
  map_comp {X Y Z} f g := GameCoherence.Arrow.ext
    (keep_comp (X := X) (Y := Y) (Z := Z) f.base g.base) rfl

theorem loss_observe (test : C → Prop) (f : X ⟶ Y) :
    ((observe test).map f).loss = ((forget C).map f).loss := rfl

/-- Retaining the same register preserves the input-weighted distance,
even for an infinite support and without independence of the register. -/
theorem edist_observe (test : C → Prop) (f g : X ⟶ Y) :
    edist ((observe test).map f) ((observe test).map g) =
      edist ((forget C).map f) ((forget C).map g) := by
  have h := GeneralKernelVariation.frame_eq X.frame.law Prod.fst Prod.snd
    f.base.kernel g.base.kernel
  rw [X.frame.marginal] at h
  exact h

end Framed
end CorrelatedGameFrames
end
end CryptoLogic.Polygraph.Experiment
