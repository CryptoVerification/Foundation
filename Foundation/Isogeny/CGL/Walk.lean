module

public import Foundation.Isogeny.CGL.Trace

/-!
# Binary Charles–Goren–Lauter hash

The state stores an equation and the forbidden kernel at x = 0. A public
choice of root orders the two permitted kernels. All updates use field
operations, and the final digest is the j-invariant of the last curve.
-/

@[expose] public section

namespace CGL

variable {F : Type} [Field F]

/-- Bits are consumed least significant first. -/
def bits {n : Nat} (m : BitVec n) : List Bool :=
  List.ofFn fun i : Fin n => m.getLsbD i

theorem bits_injective {n : Nat} : Function.Injective (@bits n) := by
  intro x y h
  exact BitVec.eq_of_getLsbD_eq fun i hi =>
    congrFun (List.ofFn_injective h) ⟨i, hi⟩

/-- Order the remaining torsion roots using a public field enumeration. -/
def search [DecidableEq F] (order : List F) (E : Curve F) : F :=
  (order.find? fun r => decide (r ^ 2 + E.a * r + E.b = 0)).getD 0

theorem search_root [DecidableEq F] (order : List F) (full : ∀ x, x ∈ order) (E : Curve F)
    (exists_root : ∃ r, r ^ 2 + E.a * r + E.b = 0) :
    search order E ^ 2 + E.a * search order E + E.b = 0 := by
  unfold search
  cases he : order.find? (fun r => decide (r ^ 2 + E.a * r + E.b = 0)) with
  | none =>
    obtain ⟨x, hx⟩ := exists_root
    exact False.elim ((List.find?_eq_none.mp he x (full x)) (decide_eq_true hx))
  | some x =>
    have h := List.find?_some he
    exact of_decide_eq_true h

variable (root : Curve F → F)

/-- Mark the subgroup selected by the next bit. -/
def choose (E : Curve F) (b : Bool) : Curve F :=
  E.mark (if b then -E.a - root E else root E)

/-- Change coordinates, take the quotient and retain the forbidden kernel. -/
def step (E : Curve F) (b : Bool) : Curve F := (choose root E b).quotient

/-- Stream the message without storing the walk. -/
def run (E : Curve F) (m : List Bool) : Curve F := m.foldl (step root) E

/-- CGL with output in the quadratic field. -/
def hash (E : Curve F) (m : List Bool) : F := (run root E m).digest

/-- The sequence of directed edges, for comparison with the graph game. -/
def path (E : Curve F) : List Bool → List F
  | [] => []
  | b :: bs => (choose root E b).dart :: path (step root E b) bs

theorem run_append (E : Curve F) (m n : List Bool) :
    run root E (m ++ n) = run root (run root E m) n :=
  List.foldl_append

theorem path_length (E : Curve F) (m : List Bool) : (path root E m).length = m.length := by
  induction m generalizing E with
  | nil => rfl
  | cons b bs ih => simp [path, ih]

variable [Fintype F] [DecidableEq F]

/-- Trace criterion in characteristic p. -/
def Valid (E : Curve F) : Prop := E.Regular ∧ (ringChar F : ℤ) ∣ E.trace

/-- Field and torsion hypotheses for the standard supersingular component.
These are local arithmetic facts, independent of any message or adversary. -/
structure Parameters (root : Curve F → F) : Prop where
  /-- The base characteristic is odd. -/
  odd : ringChar F ≠ 2
  /-- The field is quadratic over the prime field. -/
  quadratic : Fintype.card F = ringChar F ^ 2
  /-- Exceptional j-invariants are excluded on this component. -/
  nonexceptional : ∀ E : Curve F, Valid E → E.digest ≠ 0 ∧ E.digest ≠ 1728
  /-- Public choice of a root of the residual quadratic. -/
  torsion : ∀ E : Curve F, Valid E → root E ^ 2 + E.a * root E + E.b = 0

/-- The graph of two-isogenies expressed as dart labels. -/
def Edge (d : F) : Prop := ∃ E : Curve F, Valid E ∧ E.dart = d

/-- A directed path without immediate reversals. The initial forbidden dart,
if present, belongs to the starting vertex. -/
def Walk (v : F) (back : Option F) : List F → F → Prop
  | [], w => v = w
  | d :: ds, w => Edge d ∧ vertex d = v ∧ some d ≠ back ∧
    Walk (vertex (dual d)) (some (dual d)) ds w

variable {root}

theorem Valid.quotient (odd : ringChar F ≠ 2) {E : Curve F} (h : Valid E) :
    Valid E.quotient :=
  ⟨E.quotient_regular (Ring.two_ne_zero odd) h.1, by
    rw [E.quotient_trace odd h.1.1]; exact h.2⟩

theorem Edge.reverse (odd : ringChar F ≠ 2) {d : F} (h : Edge d) :
    Edge (dual d) ∧ dual (dual d) = d := by
  obtain ⟨E, he, rfl⟩ := h
  have hq := he.quotient odd
  rw [← E.quotient_dart he.1]
  exact ⟨⟨_, hq, rfl⟩, by
    rw [← E.quotient.quotient_dart hq.1, E.double_quotient (Ring.two_ne_zero odd)]⟩

namespace Parameters

variable (P : Parameters root) {E : Curve F}

include P

theorem chosen (h : Valid E) (b : Bool) :
    Valid (choose root E b) ∧ (choose root E b).digest = E.digest ∧
      (choose root E b).dart ≠ E.dart := by
  have g := E.generic_of_digest h.1 (P.nonexceptional E h).1 (P.nonexceptional E h).2
  have aux {r s : F} (k : E.Roots r s) : Valid (E.mark r) ∧
      (E.mark r).digest = E.digest ∧ (E.mark r).dart ≠ E.dart :=
    ⟨⟨k.regular h.1, by rw [E.mark_trace P.odd k]; exact h.2⟩, k.same h.1,
      k.no_reverse h.1 g⟩
  have k := Curve.roots (E := E) (P.torsion E h)
  cases b
  · exact aux k
  · exact aux k.swap

theorem step_valid (h : Valid E) (b : Bool) : Valid (step root E b) :=
  (P.chosen h b).1.quotient P.odd

theorem run_valid (h : Valid E) (m : List Bool) : Valid (run root E m) := by
  induction m generalizing E with
  | nil => exact h
  | cons b bs ih => exact ih (P.step_valid h b)

theorem bit_injective (h : Valid E) :
    Function.Injective fun b => (choose root E b).dart := by
  have g := E.generic_of_digest h.1 (P.nonexceptional E h).1 (P.nonexceptional E h).2
  have ne := (Curve.roots (E := E) (P.torsion E h)).distinct h.1 g
  intro b c e
  cases b <;> cases c
  · rfl
  · exact False.elim (ne e)
  · exact False.elim (ne e.symm)
  · rfl

theorem injective (h : Valid E) : Function.Injective (path root E) := by
  intro x
  induction x generalizing E with
  | nil => intro y hy; cases y <;> simp_all only [path, reduceCtorEq]
  | cons b bs ih =>
    intro y hy
    cases y with
    | nil => contradiction
    | cons c cs =>
      rw [path, path, List.cons.injEq] at hy
      obtain rfl := P.bit_injective h hy.1
      rw [ih (P.step_valid h b) hy.2]

theorem correct (h : Valid E) (m : List Bool) (back : Option F)
    (hb : back = none ∨ back = some E.dart) :
    Walk E.digest back (path root E m) (hash root E m) := by
  induction m generalizing E back with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hc, he, hn⟩ := P.chosen h b
    rw [path, Walk]
    refine ⟨⟨_, hc, rfl⟩, he, ?_, ?_⟩
    · rcases hb with rfl | rfl
      · exact nofun
      · exact fun e => hn (Option.some.inj e)
    · rw [← Curve.quotient_dart _ hc.1]
      exact ih (P.step_valid h b) _ (Or.inr rfl)

end Parameters
end CGL
