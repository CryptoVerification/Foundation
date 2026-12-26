import Foundation.Logic.Category
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-! Finite products in the polygraphic context category. Concatenation
uses the original wiring and retains every occurrence of a hypothesis. -/

namespace Foundation.Logic.Context

open CategoryTheory CategoryTheory.Limits
open Polygraph (Cell Wiring)
open Polygraph.Context (append append_left append_right)

universe j r
set_option backward.isDefEq.respectTransparency false

variable {T : Presentation.{j, r}} {Γ Δ Θ : Context T}

def coordinates (Γ : Context T) : Fan (fun i => singleton (Γ.claim i)) :=
  Fan.mk Γ (Cell.projection Γ)

def coordinatesLimit (Γ : Context T) : IsLimit (coordinates Γ) :=
  Fan.IsLimit.mk _ (fun s => Cell.tuple s.proj)
    (fun s i => Cell.tuple_projection s.proj i)
    (fun s m h => by
      change m = Cell.tuple s.proj
      exact (Cell.tuple_eta m).symm.trans (congrArg Cell.tuple (funext h)))

private def relabel {A B : T.Judgment} (h : A = B) (d : Derivation T Γ A) :
    Derivation T Γ B := h ▸ d

private theorem relabel_cancel {A B : T.Judgment} (h : A = B) (d : Derivation T Γ A) :
    relabel h.symm (relabel h d) = d := by cases h; rfl

private theorem sub_slot (f : Θ ⟶ Γ) (i : Fin Γ.length) {A : T.Judgment}
    (h : Γ.claim i = A) :
    (h ▸ Derivation.hypothesis (Γ := Γ) i : Derivation T Γ A).substitute f.forest =
      relabel h (f.forest i) := by cases h; rfl

def fst (Γ Δ : Context T) : append Γ Δ ⟶ Γ := Cell.ofDiagram (.wiring (Wiring.left Γ Δ))

def snd (Γ Δ : Context T) : append Γ Δ ⟶ Δ := Cell.ofDiagram (.wiring (Wiring.right Γ Δ))

def pair (f : Θ ⟶ Γ) (g : Θ ⟶ Δ) : Θ ⟶ append Γ Δ :=
  Cell.ofForest <| Fin.addCases (motive := fun i => Derivation T Θ ((append Γ Δ).claim i))
    (fun i => relabel (append_left Γ Δ i).symm (f.forest i))
    (fun i => relabel (append_right Γ Δ i).symm (g.forest i))

private theorem forest_fst (m : Θ ⟶ append Γ Δ) (i : Fin Γ.length) :
    Cell.forest (m ≫ fst Γ Δ) i =
      relabel (append_left Γ Δ i) (m.forest (Fin.castAdd Δ.length i)) := by
  rw [forest_comp]
  exact sub_slot m _ (append_left Γ Δ i)

private theorem forest_snd (m : Θ ⟶ append Γ Δ) (i : Fin Δ.length) :
    Cell.forest (m ≫ snd Γ Δ) i =
      relabel (append_right Γ Δ i) (m.forest (Fin.natAdd Γ.length i)) := by
  rw [forest_comp]
  exact sub_slot m _ (append_right Γ Δ i)

theorem pair_fst (f : Θ ⟶ Γ) (g : Θ ⟶ Δ) : pair f g ≫ fst Γ Δ = f := by
  apply Cell.ext
  funext i
  rw [forest_fst, pair, Cell.forest_ofForest, Fin.addCases_left]
  exact relabel_cancel _ _

theorem pair_snd (f : Θ ⟶ Γ) (g : Θ ⟶ Δ) : pair f g ≫ snd Γ Δ = g := by
  apply Cell.ext
  funext i
  rw [forest_snd, pair, Cell.forest_ofForest, Fin.addCases_right]
  exact relabel_cancel _ _

theorem pair_eta (m : Θ ⟶ append Γ Δ) :
    pair (m ≫ fst Γ Δ) (m ≫ snd Γ Δ) = m := by
  apply Cell.ext
  funext i
  refine Fin.addCases (motive := fun i => Cell.forest (pair (m ≫ fst Γ Δ) (m ≫ snd Γ Δ)) i =
    m.forest i) (fun j => ?_) (fun j => ?_) i
  · rw [pair, Cell.forest_ofForest, Fin.addCases_left, forest_fst, relabel_cancel]
  · rw [pair, Cell.forest_ofForest, Fin.addCases_right, forest_snd, relabel_cancel]

def appendLimit (Γ Δ : Context T) : IsLimit (BinaryFan.mk (fst Γ Δ) (snd Γ Δ)) :=
  BinaryFan.isLimitMk (fun s => pair s.fst s.snd)
    (fun _ => pair_fst _ _) (fun _ => pair_snd _ _)
    (fun _ m l r => by rw [← l, ← r, pair_eta])

instance finiteProducts (T : Presentation.{j, r}) : HasFiniteProducts (Context T) := by
  let : HasTerminal (Context T) := (emptyTerminal T).hasTerminal
  let : ∀ {Γ Δ : Context T}, HasLimit (Limits.pair Γ Δ) :=
    fun {Γ Δ} => HasLimit.mk ⟨_, appendLimit Γ Δ⟩
  let : HasBinaryProducts (Context T) := hasBinaryProducts_of_hasLimit_pair _
  exact hasFiniteProducts_of_has_binary_and_terminal

end Foundation.Logic.Context
namespace Foundation.Logic.Model

open CategoryTheory CategoryTheory.Limits

universe j r v
variable {T : Presentation.{j, r}}

/-- Interpreting the entire context gives the product of the interpretations
of its judgments, also for the empty list and truth-valued models. -/
def coordinatesLimit (M : Model.{j, r, v} T) (Γ : Context T) :
    IsLimit (M.semantics.mapCone Γ.coordinates) := by
  refine (Fan.isLimitMapConeEquiv M.semantics _ Γ.coordinates).symm ?_
  refine Fan.IsLimit.mk _ (fun s => ↾fun x => PLift.up fun i => (s.proj i x).down 0) ?_ ?_
  · intro s i
    apply ConcreteCategory.hom_ext
    intro x
    apply congrArg PLift.up
    funext j
    change (s.proj i x).down 0 = (s.proj i x).down j
    rw [Fin.eq_zero j]
  · intro s m h
    apply ConcreteCategory.hom_ext
    intro x
    apply congrArg PLift.up
    funext i
    exact congrArg (fun e => e.down 0) (ConcreteCategory.congr_hom (h i) x)

end Foundation.Logic.Model
