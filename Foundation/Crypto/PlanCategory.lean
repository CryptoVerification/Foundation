module

public import Foundation.Crypto.Plan
public import Mathlib.CategoryTheory.Category.KleisliCat
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Data.List.Monad

/-!
# Plans as morphisms

Simultaneous substitution of machine-typed compilation plans. The evaluator goes contravariantly
to the list Kleisli category. In particular, repeated calls to the same position are still
repeated outputs.
-/

@[expose] public section

namespace Crypto

open CategoryTheory

variable {K : CodeSystem}

namespace Plan
variable {l k n : Nat} {M : Fin l → K.Machine} {N : Fin k → K.Machine}
  {R : Fin n → K.Machine} {m : K.Machine}

theorem substitute_id (t : Plan K M m) :
    t.substitute (fun i => hypothesis i _ rfl) = t := by
  induction t with
  | hypothesis i m h => subst m; rfl
  | unary c _ ih => exact congrArg (unary c) ih
  | binary c d _ _ ih jh => exact congrArg₂ (binary c d) ih jh

theorem substitute_assoc (t : Plan K M m)
    (f : ∀ i, Plan K N (M i)) (g : ∀ i, Plan K R (N i)) :
    (t.substitute f).substitute g = t.substitute (fun i => (f i).substitute g) := by
  induction t with
  | hypothesis i m h => subst m; rfl
  | unary c _ ih => exact congrArg (unary c) ih
  | binary c d _ _ ih jh => exact congrArg₂ (binary c d) ih jh

/-- Retain the dependency of each output type on its assumption position. -/
def emit {m} : Plan K M m → K.Code m → List (Σ i, K.Code (M i))
  | .hypothesis i _ h, code => [⟨i, h ▸ code⟩]
  | .unary c child, code => child.emit (c.run code)
  | .binary c d left right, code => left.emit (c.run code) ++ right.emit (d.run code)

theorem emit_run (t : Plan K M m) (code : K.Code m) :
    (t.emit code).map (fun x => (x.1, (⟨M x.1, x.2⟩ : Sigma K.Code))) = t.run code := by
  induction t with
  | hypothesis i m h => subst m; rfl
  | unary c _ ih => exact ih (c.run code)
  | binary c d _ _ ih jh =>
      simp only [emit, run, List.map_append, ih, jh]

theorem emit_substitute (t : Plan K M m) (f : ∀ i, Plan K N (M i)) (code : K.Code m) :
    (t.substitute f).emit code = (t.emit code).flatMap (fun x => (f x.1).emit x.2) := by
  induction t with
  | hypothesis i m h => subst m; simp [substitute, emit]
  | unary c _ ih => exact ih (c.run code)
  | binary c d _ _ ih jh =>
      simp only [substitute, emit, List.flatMap_append, ih, jh]

end Plan

/-- A finite sequence of machine indices used as the boundary of a family of plans. -/
structure PlanContext (K : CodeSystem) where
  /-- The number of positions in this machine context. -/
  length : Nat
  /-- The machine expected at each position. -/
  machines : Fin length → K.Machine

namespace PlanContext

instance category (K : CodeSystem) : Category (PlanContext K) where
  Hom Γ Δ := ∀ i, Plan K Γ.machines (Δ.machines i)
  id _ := fun i => .hypothesis i _ rfl
  comp f g := fun i => (g i).substitute f
  id_comp f := funext fun i => (f i).substitute_id
  comp_id _ := rfl
  assoc f g h := funext fun i => ((h i).substitute_assoc g f).symm

/-- A requested conclusion and its code yield a list of typed requests
at the original assumptions. Composition is ordered concatenation. -/
def evaluation (K : CodeSystem) : (PlanContext K)ᵒᵖ ⥤ KleisliCat List where
  obj Γ := KleisliCat.mk List (Σ i, K.Code (Γ.unop.machines i))
  map f := fun x => (f.unop x.1).emit x.2
  map_id _ := rfl
  map_comp f g := funext fun x => (f.unop x.1).emit_substitute g.unop x.2

end PlanContext
end Crypto
