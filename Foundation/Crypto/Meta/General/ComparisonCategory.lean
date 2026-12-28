module

public import Foundation.Crypto.Logic.General.QuantitativeReduction
public import Foundation.Crypto.Meta.General.CompilerCategory

/-!
# The category of computational comparisons

Extensional computational comparisons from the polygraph. These
morphisms record exactly the four observations used by the existing
comparison relations and must be implemented by a quantitative reduction.
A constant statistical loss is allowed.
-/

@[expose] public section

open Crypto (CodeSystem CompilerChain)

namespace CryptoLogic.General

open CategoryTheory
open scoped ENNReal


structure QuantitativeObject (K : CodeSystem) where
  machine : K.Machine
  spec : SecurityObject.{0, 0} K machine

namespace QuantitativeObject

variable {K : CodeSystem} {X Y Z : QuantitativeObject K}

abbrev of {m : K.Machine} (X : SecurityObject.{0, 0} K m) : QuantitativeObject K := ⟨m, X⟩

structure Hom (X Y : QuantitativeObject K) where
  families : InstanceFamily X.spec.goal → InstanceFamily Y.spec.goal
  packets : X.spec.Packet → Y.spec.Packet
  programs : K.Code X.machine → K.Code Y.machine
  loss : AdvantageBound
  realized : ∃ r : QuantitativeReduction X.spec Y.spec, r.reduction.mapFamily = families ∧
    r.runPacket = packets ∧ r.compiler.run = programs ∧ r.reduction.loss = loss

namespace Hom

def ofReduction (r : QuantitativeReduction X.spec Y.spec) : Hom X Y :=
  ⟨r.reduction.mapFamily, r.runPacket, r.compiler.run, r.reduction.loss, r, rfl, rfl, rfl, rfl⟩

theorem ext {f g : Hom X Y} (hf : f.families = g.families) (hp : f.packets = g.packets)
    (hc : f.programs = g.programs) (hl : f.loss = g.loss) : f = g := by
  cases f; cases g
  cases hf; cases hp; cases hc; cases hl
  rfl

def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  families := g.families ∘ f.families
  packets := g.packets ∘ f.packets
  programs := g.programs ∘ f.programs
  loss := f.loss.comp g.loss
  realized := by
    obtain ⟨r, rf, rp, rc, rl⟩ := f.realized
    obtain ⟨s, sf, sp, sc, sl⟩ := g.realized
    refine ⟨r.comp s, ?_⟩
    rw [← rf, ← rp, ← rc, ← rl, ← sf, ← sp, ← sc, ← sl]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem bounded (f : Hom X Y) (F ε) (h : Y.spec.Bounded (f.families F) ε) :
    X.spec.Bounded F (fun n => f.loss.eval n (ε n)) := by
  obtain ⟨r, hf, _, _, hl⟩ := f.realized
  rw [← hf] at h
  rw [← hl]
  exact r.bounded F ε h

theorem secure (f : Hom X Y) (negligible : f.loss.PreservesNegligible) (F)
    (h : Y.spec.Secure (f.families F)) : X.spec.Secure F := by
  obtain ⟨r, hf, _, _, hl⟩ := f.realized
  rw [← hf] at h
  rw [← hl] at negligible
  exact (r.promote negligible).secure F h

end Hom

instance category (K : CodeSystem) : Category (QuantitativeObject K) where
  Hom := Hom
  id X := Hom.ofReduction (.id X.spec)
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def families (K : CodeSystem) : QuantitativeObject K ⥤ Type where
  obj X := InstanceFamily X.spec.goal
  map f := ↾f.families
  map_id _ := rfl
  map_comp _ _ := rfl

def packets (K : CodeSystem) : QuantitativeObject K ⥤ Type where
  obj X := X.spec.Packet
  map f := ↾f.packets
  map_id _ := rfl
  map_comp _ _ := rfl

def programs (K : CodeSystem) : QuantitativeObject K ⥤ Type where
  obj X := K.Code X.machine
  map f := ↾f.programs
  map_id _ := rfl
  map_comp _ _ := rfl

def losses (K : CodeSystem) : (QuantitativeObject K)ᵒᵖ ⥤ PartOrd.{0} where
  obj _ := PartOrd.of (Nat → ℝ≥0∞)
  map f := PartOrd.ofHom ⟨fun ε n => f.unop.loss.eval n (ε n),
    fun _ _ h n => f.unop.loss.monotone n (h n)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem represented (f : X ⟶ Y) : ∃ r : QuantitativeReduction X.spec Y.spec,
    Hom.ofReduction (X := X) (Y := Y) r = f := by
  obtain ⟨r, hf, hp, hc, hl⟩ := f.realized
  exact ⟨r, Hom.ext hf hp hc hl⟩

def familyProjection (K : CodeSystem) : packets K ⟶ families K where
  app _ := ↾fun x => x.1
  naturality _ _ f := by
    obtain ⟨r, rfl⟩ := represented f
    rfl

def emitted (K : CodeSystem) : packets K ⟶ programs K where
  app _ := ↾fun x => x.2.2.code
  naturality _ _ f := by
    obtain ⟨r, rfl⟩ := represented f
    apply ConcreteCategory.hom_ext
    intro x
    exact r.code_eq x.1 x.2.1 x.2.2

end QuantitativeObject

variable {K : CodeSystem} {m n k : K.Machine} {X : SecurityObject.{0, 0} K m}
  {Y : SecurityObject.{0, 0} K n} {Z : SecurityObject.{0, 0} K k}

namespace QuantitativeReduction

def arrow (r : QuantitativeReduction X Y) : QuantitativeObject.of X ⟶ QuantitativeObject.of Y :=
  QuantitativeObject.Hom.ofReduction r

theorem arrow_id (X : SecurityObject.{0, 0} K m) :
    (id X).arrow = 𝟙 (QuantitativeObject.of X) := rfl

theorem arrow_comp (r : QuantitativeReduction X Y) (s : QuantitativeReduction Y Z) :
    (r.comp s).arrow = r.arrow ≫ s.arrow := rfl

theorem arrow_eq_iff (r s : QuantitativeReduction X Y) :
    r.arrow = s.arrow ↔ QuantitativeComparison r s := by
  constructor
  · intro h
    exact ⟨congrFun (congrArg QuantitativeObject.Hom.families h),
      congrFun (congrArg QuantitativeObject.Hom.packets h),
      congrFun (congrArg QuantitativeObject.Hom.programs h),
      fun n ε => congrArg (fun f : QuantitativeObject.of X ⟶ QuantitativeObject.of Y =>
        f.loss.eval n ε) h⟩
  · intro h
    refine QuantitativeObject.Hom.ext (funext h.families) (funext h.packets)
      (funext h.programs) ?_
    have heq : r.reduction.loss.eval = s.reduction.loss.eval := funext fun n => funext (h.loss n)
    exact (show ∀ a b : AdvantageBound, a.eval = b.eval → a = b from by
      intro a b h
      cases a; cases b
      cases h
      rfl) _ _ heq

end QuantitativeReduction

namespace CertifiedReduction

def observed (r : CertifiedReduction X Y) : QuantitativeObject.of X ⟶ QuantitativeObject.of Y :=
  (QuantitativeReduction.ofCertified r).arrow

theorem observed_eq_iff (r s : CertifiedReduction X Y) :
    r.observed = s.observed ↔ CertifiedComparison r s := by
  unfold observed
  rw [QuantitativeReduction.arrow_eq_iff]
  exact ⟨fun h => ⟨h.families, h.packets, h.programs, h.loss⟩,
    fun h => ⟨h.families, h.packets, h.programs, h.loss⟩⟩

theorem observed_comp (r : CertifiedReduction X Y) (s : CertifiedReduction Y Z) :
    (r.comp s).observed = r.observed ≫ s.observed := rfl

end CertifiedReduction

/-- Extensional comparison can forget the particular chain of instructions.
The family, packet, emitted program and loss are all retained. -/
def CertifiedObject.observe (K : CodeSystem) : CertifiedObject.{0, 0} K ⥤ QuantitativeObject K where
  obj X := QuantitativeObject.of X.exec.spec
  map f := f.asReduction.observed
  map_id _ := rfl
  map_comp f g := by
    refine QuantitativeObject.Hom.ext rfl rfl ?_ rfl
    funext code
    change (f.implementation.chain.append g.implementation.chain).toCompiler.run code =
      g.implementation.chain.toCompiler.run (f.implementation.chain.toCompiler.run code)
    rw [CompilerChain.run_toCompiler, CompilerChain.run_toCompiler, CompilerChain.run_toCompiler,
      CompilerChain.run_append]

theorem CertifiedReduction.observe_arrow (r : CertifiedReduction X Y) :
    (CertifiedObject.observe K).map r.arrow = r.observed := by
  refine QuantitativeObject.Hom.ext rfl rfl ?_ rfl
  funext code
  exact (r.compiler.chain.run_toCompiler code).trans (r.compiler.chain_run code)

end CryptoLogic.General
