module

public import Foundation.UC.Family
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Statistical realization as a thin category

For a fixed family of honest interfaces, an arrow from a protocol to a specification
means the former statistically realizes the latter. Concrete simulator data remains
available through the separate `Simulates` rules.
-/

@[expose] public section

namespace UC

open CategoryTheory

/-- Bundle the network interface together with the reactive system. -/
structure Resource (H : Nat → Port) where
  /-- Private interface available to the adversarial converter. -/
  network : Nat → Port
  /-- One resource for each security parameter. -/
  system : Family H network

namespace Resource

variable {H K : Nat → Port}

instance : Preorder (Resource H) where
  le R F := Statistical R.system F.system
  le_refl R := Statistical.refl R.system
  le_trans _ _ _ := Statistical.trans

theorem arrow_iff (R F : Resource H) :
    Nonempty (R ⟶ F) ↔ Statistical R.system F.system :=
  ⟨fun ⟨f⟩ => leOfHom f, fun h => ⟨homOfLE h⟩⟩

/-- Assemble two independent resources with tagged ports. -/
noncomputable def par (R : Resource H) (U : Resource K) :
    Resource (fun n => H n ⊞ K n) :=
  ⟨fun n => R.network n ⊞ U.network n, fun n => (R.system n).par (U.system n)⟩

/-- Simultaneously replace both inputs to a parallel assembly. -/
noncomputable def parallel (H K : Nat → Port) :
    (Resource H × Resource K) ⥤ Resource (fun n => H n ⊞ K n) :=
  Monotone.functor (f := fun x : Resource H × Resource K => x.1.par x.2)
    fun _ _ h => Statistical.par h.1 h.2

/-- Lift any realization arrow through an outer protocol. -/
noncomputable def wrap (p : ∀ n, Converter (H n) (K n)) : Resource H ⥤ Resource K :=
  Monotone.functor (f := fun R : Resource H =>
    (⟨R.network, fun n => (R.system n).wrap (p n)⟩ : Resource K))
    fun _ _ h => Statistical.wrap h p

/-- Polynomially many simultaneous uses act functorially on realization arrows. -/
noncomputable def sessions (H : Nat → Port) {k : Nat → Nat} (hk : PolynomiallyBounded k) :
    Resource H ⥤ Resource (fun n => (H n).copies (k n)) :=
  Monotone.functor (f := fun R : Resource H =>
    (⟨fun n => (R.network n).copies (k n), fun n => (R.system n).copies (k n)⟩ :
      Resource (fun n => (H n).copies (k n))))
    fun _ _ h => Statistical.copies h hk

end Resource
end UC
