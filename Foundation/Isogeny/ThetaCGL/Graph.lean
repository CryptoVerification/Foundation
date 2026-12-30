module

public import Foundation.Isogeny.ThetaCGL.Walk

/-!
# From rooted equations to CGL darts

A local exception predicate is kept separate. This allows the standard
dart representation when the path avoids additional automorphisms, even
if the full graph contains such vertices.
-/

@[expose] public section

namespace ThetaCGL

open CGL (Curve Valid Walk)

variable {F : Type} [Field F]

/-- Each source vertex admits distinct dart labels for the three kernels. -/
def Clean (E : Curve F) : List F → Prop
  | [] => True
  | r :: rs => E.Generic ∧ Clean (move E r) rs

/-- Forget root coordinates, keeping only the corresponding CGL darts. -/
def project (E : Curve F) : List F → List F
  | [] => []
  | r :: rs => (E.mark r).dart :: project (move E r) rs

theorem project_length (E : Curve F) (rs : List F) :
    (project E rs).length = rs.length := by
  induction rs generalizing E with
  | nil => rfl
  | cons r rs ih => simp [project, ih]

private theorem chosen {E : Curve F} (reg : E.Regular) (gen : E.Generic)
    {r s : F} (hr : r ^ 2 + E.a * r + E.b = 0) (hs : s ^ 2 + E.a * s + E.b = 0)
    (he : (E.mark r).dart = (E.mark s).dart) : r = s := by
  have h : (r - s) * (s - (-E.a - r)) = 0 := by
    rw [show (r - s) * (s - (-E.a - r)) =
      (r ^ 2 + E.a * r + E.b) - (s ^ 2 + E.a * s + E.b) by ring, hr, hs, sub_zero]
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · rw [sub_eq_zero.mp h] at he
    exact False.elim ((CGL.Curve.roots (E := E) hr).distinct reg gen he)

variable [Fintype F] [DecidableEq F] {E : Curve F} {rs ss : List F}

theorem Clean.walk (clean : Clean E rs) (ok : Legal E rs)
    (odd : ringChar F ≠ 2) (v : Valid E)
    (back : Option F) (hb : back = none ∨ back = some E.dart) :
    Walk E.digest back (project E rs) (follow E rs).digest := by
  induction rs generalizing E back with
  | nil => rfl
  | cons r rs ih =>
    have k := CGL.Curve.roots (E := E) ok.2.1
    have reg := k.regular v.1
    have vm : Valid (E.mark r) := ⟨reg, by rw [E.mark_trace odd k]; exact v.2⟩
    rw [project, CGL.Walk]
    refine ⟨⟨_, vm, rfl⟩, k.same v.1, ?_, ?_⟩
    · rcases hb with rfl | rfl
      · exact nofun
      · exact fun e => k.no_reverse v.1 clean.1 (Option.some.inj e)
    · rw [← CGL.Curve.quotient_dart _ reg]
      exact ih clean.2 ok.2.2 (vm.quotient odd) _ (Or.inr rfl)

theorem Clean.injective (clean : Clean E rs) (ok : Legal E rs) (other : Legal E ss)
    (odd : ringChar F ≠ 2) (v : Valid E) (he : project E rs = project E ss) :
    rs = ss := by
  induction rs generalizing E ss with
  | nil => cases ss <;> simp_all only [project, reduceCtorEq]
  | cons r rs ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      rw [project, project, List.cons.injEq] at he
      obtain rfl := chosen v.1 clean.1 ok.2.1 other.2.1 he.1
      rw [ih clean.2 ok.2.2 other.2.2 (valid_move odd v ok.2.1) he.2]

end ThetaCGL
