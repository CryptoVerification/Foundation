import Foundation.Crypto.PlanCategory
import Foundation.Crypto.Proof

/-! Executable morphisms in the existing polygraphic category. -/

namespace Crypto

open CategoryTheory

universe a b p
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false

variable {K : CodeSystem} {L : Language.{a, b} K}
  {P : Params.{a, b, p} L}

/-- A registered proof with one conclusion. -/
abbrev Arrow (Γ : Crypto.Context P) (X : L.Object) (F : P.Family X) :=
  Γ ⟶ Foundation.Logic.Context.singleton (T := presentation P) ⟨X, F⟩

/-- Pure compilation requires no interpretation of security or parameters. -/
def compile (P : Params L) : Crypto.Context P ⥤ PlanContext K where
  obj Γ := ⟨Γ.length, Proof.machines Γ⟩
  map f := fun i => Proof.plan (f.forest i)
  map_id _ := rfl
  map_comp f g := by
    funext i
    rw [Foundation.Logic.Context.forest_comp]
    exact Proof.plan_substitute (g.forest i) f.forest

/-- Executable semantics requests code at the conclusion, then emits code
at the hypotheses. The arrow in this Kleisli category points backwards. -/
def programs (P : Params L) : (Crypto.Context P)ᵒᵖ ⥤ KleisliCat List :=
  (compile P).op ⋙ PlanContext.evaluation K

section
variable {Γ Δ : Crypto.Context P}

/-- Projecting away dependent type information recovers the original
interpreter on every coordinate, in order and with multiplicities. -/
theorem programs_run (f : Γ ⟶ Δ) (i : Fin Δ.length) (code : K.Code (L.machine (Δ.claim i).object)) :
    ((programs P).map f.op ⟨i, code⟩).map
      (fun x => (x.1, (⟨L.machine (Γ.claim x.1).object, x.2⟩ : Sigma K.Code))) =
        (Proof.plan (f.forest i)).run code :=
  (Proof.plan (f.forest i)).emit_run code

end
end Crypto
