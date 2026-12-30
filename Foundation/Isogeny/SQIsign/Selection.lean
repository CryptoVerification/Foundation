module

public import Foundation.Isogeny.Quadratic
public import Foundation.Isogeny.SQIsign.Orbit
public import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases

/-!
# Canonical coefficient and point chart in Algorithm 4.126
-/

@[expose] public section

namespace SQIsign.Theta

open Isogeny Modulus

variable {p : Nat}

/-- Definition 4.2.1 compares the imaginary component first. -/
def key (x : K p) : ℕ ×ₗ ℕ := toLex (x.im.val, x.re.val)

theorem key_lt (x y : K p) :
    key x < key y ↔ x.im.val < y.im.val ∨ x.im.val = y.im.val ∧ x.re.val < y.re.val :=
  Prod.Lex.toLex_lt_toLex

variable [Modulus p]

theorem key_injective : Function.Injective (key (p := p)) := by
  intro x y h
  have e := Prod.mk.inj (toLex.injective h)
  exact QuadraticAlgebra.ext (ZMod.val_injective p e.2) (ZMod.val_injective p e.1)

omit [Modulus p] in
def scan (v : Fin 6 → K p) (best : Fin 6) : List (Fin 6) → Fin 6
  | [] => best
  | j :: js => scan v (if key (v best) < key (v j) then j else best) js

/-- A strict update keeps the earlier index on ties. -/
def choose (v : Fin 6 → K p) := scan v 0 [1,2,3,4,5]

omit [Modulus p] in
private theorem scan_max (v : Fin 6 → K p) (best j : Fin 6) (js : List (Fin 6))
    (h : j = best ∨ j ∈ js) : key (v j) ≤ key (v (scan v best js)) := by
  induction js generalizing best j with
  | nil => simp at h; simp [h, scan]
  | cons k js ih =>
    rw [scan]
    have le (c : Fin 6) (hb : key (v best) ≤ key (v c)) (hk : key (v k) ≤ key (v c)) :
        key (v j) ≤ key (v (scan v c js)) := by
      rw [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact hb.trans (ih c c (.inl rfl))
      · exact hk.trans (ih c c (.inl rfl))
      · exact ih c j (.inr h)
    split
    · exact le k (le_of_lt ‹_›) le_rfl
    · exact le best le_rfl (le_of_not_gt ‹_›)

omit [Modulus p] in
theorem choose_max (v : Fin 6 → K p) (j : Fin 6) :
    key (v j) ≤ key (v (choose v)) := by
  apply scan_max
  fin_cases j <;> decide

/-- Coefficient and matching chart, on the regular domain. -/
def select (a b i : K p) : K p × Chart (K p) :=
  let v := candidates a b i
  let j := choose v
  (v j, chart a b i j)

variable {a b i : K p}

theorem selected (h : Regular a b) (hi : i^2 = -1) :
    (select a b i).2.Valid ∧ (select a b i).1 ^ 2 ≠ 4 ∧
    CGL.vertex ((select a b i).1 ^ 2) = CGL.vertex (mont a b ^ 2) := by
  have hw := regular_candidates h hi (choose (candidates a b i))
  exact ⟨charts h.odd hi h.left h.right h.diff _, hw, (orbit h hi hw).mpr ⟨_,rfl⟩⟩

theorem maximal (h : Regular a b) (hi : i^2 = -1) {w : K p} (hw : w^2 ≠ 4)
    (eq : CGL.vertex (w^2) = CGL.vertex (mont a b ^ 2)) :
    key w ≤ key (select a b i).1 := by
  obtain ⟨j,rfl⟩ := (orbit h hi hw).mp eq
  exact choose_max _ j

/-- Different regular null points and either choice of square root of -1
give the same selected coefficient for the same j-invariant. -/
theorem invariant {c d k : K p} (h : Regular a b) (hi : i^2 = -1)
    (g : Regular c d) (hk : k^2 = -1)
    (eq : CGL.vertex (mont a b ^ 2) = CGL.vertex (mont c d ^ 2)) :
    (select a b i).1 = (select c d k).1 := by
  obtain ⟨_, ha, ea⟩ := selected h hi
  obtain ⟨_, hc, ec⟩ := selected g hk
  exact key_injective (le_antisymm (maximal g hk ha (ea.trans eq))
    (maximal h hi hc (ec.trans eq.symm)))

/-- A normalized coefficient is the output of the comparison loop. -/
def Normalized (x : K p) : Prop :=
  ∃ a b i : K p, Regular a b ∧ i^2 = -1 ∧ (select a b i).1 = x

/-- Discharge the representative condition in a polarized comparison by
checking equality of j-invariants only at degree one. -/
theorem canonical {C : Type} (f : C ↪ K p) {x y : C} (hx : Normalized (f x))
    (hy : Normalized (f y)) {l : Nat}
    (eq : l = 1 → CGL.vertex (f x ^ 2) = CGL.vertex (f y ^ 2)) :
    l = 1 → x = y := by
  obtain ⟨a,b,i,h,hi,ex⟩ := hx
  obtain ⟨c,d,k,g,hk,ey⟩ := hy
  intro e
  apply f.injective
  rw [← ex, ← ey]
  apply invariant h hi g hk
  rw [← (selected h hi).2.2, ← (selected g hk).2.2, ex, ey, eq e]

end SQIsign.Theta
