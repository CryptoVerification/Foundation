module

public import Foundation.Crypto.Logic.Polygraph.GameCoherence
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The category of directed game paths

The category of directed game paths modulo the existing exact four-cells.
An arrow must be realized by an actual path. Its loss and its conditional law
on **every** input are retained. The forgetful functor lands in the category
of states and state-preserving kernels, before almost-sure identification.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.Experiment.GameCoherence

open Foundation.Probability CategoryTheory
open scoped ENNReal

universe u

noncomputable section

variable {X Y Z : Observed.{u}}

structure Arrow (X Y : Observed.{u}) where
  kernel : Kernel X.Outcome Y.Outcome
  loss : ℝ≥0∞
  realized : ∃ p : Path X Y, p.kernel = kernel ∧ p.loss = loss

namespace Arrow

theorem ext {f g : Arrow X Y} (hk : f.kernel = g.kernel) (hl : f.loss = g.loss) : f = g := by
  cases f; cases g
  cases hk; cases hl
  rfl

def ofPath (p : Path X Y) : Arrow X Y := ⟨p.kernel, p.loss, p, rfl, rfl⟩

def comp (f : Arrow X Y) (g : Arrow Y Z) : Arrow X Z where
  kernel := Kernel.seq f.kernel g.kernel
  loss := f.loss + g.loss
  realized := by
    obtain ⟨p, hp, lp⟩ := f.realized
    obtain ⟨q, hq, lq⟩ := g.realized
    exact ⟨p.seq q, congrArg₂ Kernel.seq hp hq, congrArg₂ (· + ·) lp lq⟩

theorem preserve (f : Arrow X Y) : X.program.eval.bind f.kernel = Y.program.eval := by
  obtain ⟨p, hp, _⟩ := f.realized
  rw [← hp, p.preserve]

theorem sound (f : Arrow X Y) : probabilityGap X.probability Y.probability ≤ f.loss := by
  obtain ⟨p, _, lp⟩ := f.realized
  exact lp ▸ p.sound

def coupling (f : Arrow X Y) : Coupling X.program.eval Y.program.eval where
  joint := (Coupling.transport X.program.eval f.kernel).joint
  left := (Coupling.transport X.program.eval f.kernel).left
  right := (Coupling.transport X.program.eval f.kernel).right.trans f.preserve

end Arrow

instance category : Category Observed.{u} where
  Hom := Arrow
  id X := Arrow.ofPath (.identity X)
  comp := Arrow.comp
  id_comp f := Arrow.ext (Kernel.id_seq f.kernel) (zero_add f.loss)
  comp_id f := Arrow.ext (Kernel.seq_id f.kernel) (add_zero f.loss)
  assoc f g h := Arrow.ext (Kernel.seq_assoc f.kernel g.kernel h.kernel)
    (add_assoc f.loss g.loss h.loss)

namespace Path

def arrow (p : Path X Y) : X ⟶ Y := Arrow.ofPath p

theorem arrow_identity (X : Observed.{u}) : (identity X).arrow = 𝟙 X := rfl

theorem arrow_seq (p : Path X Y) (q : Path Y Z) : (p.seq q).arrow = p.arrow ≫ q.arrow := rfl

theorem arrow_joint (p : Path X Y) : p.arrow.coupling.joint = p.joint := rfl

/-- The exact comparison relation is precisely the kernel of the map to
arrows. This uses the comparison generator of this specific game syntax. -/
theorem arrow_eq_iff (p q : Path X Y) :
    p.arrow = q.arrow ↔ Nonempty (Cell4 p q) := by
  constructor
  · intro h
    exact ⟨.generator ⟨congrFun (congrArg Arrow.kernel h), congrArg Arrow.loss h⟩⟩
  · rintro ⟨cell⟩
    exact Arrow.ext (funext cell.sound.kernel_eq) cell.sound.loss_eq

def exactSetoid (X Y : Observed.{u}) : Setoid (Path X Y) where
  r p q := Nonempty (Cell4 p q)
  iseqv := ⟨fun p => ⟨.refl p⟩, fun ⟨c⟩ => ⟨.symm c⟩, fun ⟨c⟩ ⟨d⟩ => ⟨.trans c d⟩⟩

def quotientEquiv (X Y : Observed.{u}) : Quotient (exactSetoid X Y) ≃ (X ⟶ Y) := by
  let encode : Quotient (exactSetoid X Y) → (X ⟶ Y) :=
    Quotient.lift arrow (fun p q => (arrow_eq_iff p q).mpr)
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn with | _ p =>
      induction q using Quotient.inductionOn with | _ q =>
        exact fun h => Quotient.sound ((arrow_eq_iff p q).mp h)
  · intro f
    obtain ⟨p, hp, lp⟩ := f.realized
    exact ⟨Quotient.mk _ p, Arrow.ext hp lp⟩

end Path

theorem loss_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).loss = f.loss + g.loss := rfl

/-- State-preservation is part of the codomain of this functor. -/
def states : Observed.{u} ⥤ Under (Stoch.of PUnit.{u + 1}) where
  obj X := Under.mk X.program.state
  map f := Under.homMk f.kernel (by
    funext _
    exact f.preserve)
  map_id _ := Under.UnderMorphism.ext rfl
  map_comp _ _ := Under.UnderMorphism.ext rfl

def kernels := states.{u} ⋙ Under.forget _

theorem map_path (p : Path X Y) : kernels.map p.arrow = p.kernel := rfl

/-- Keeping the allocated loss alongside the transition makes this
interpretation faithful, including on states of probability zero. -/
theorem ext_map {f g : X ⟶ Y} (hk : kernels.map f = kernels.map g)
    (hl : f.loss = g.loss) : f = g := Arrow.ext hk hl

end
end CryptoLogic.Polygraph.Experiment.GameCoherence
