module

public import Foundation.Crypto.Logic.Polygraph.MixedCircuitStatefulWiringUnion
public import Mathlib.Data.Int.ModEq

/-!
# A boundary obstruction to uniform mixed coherence

Every box on a cycle may implement the same stateful operation. Counting
top-level advances detects a long loop even when all pure wiring rules and
arbitrary mixed placements remain available. The bound concerns original
rewrite steps, with no new shortcuts in the underlying graph.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles
open Foundation.Logic.Polygraph

def sig : Signature (Nat × Nat) Unit Unit where
  PortAtom := Unit
  inputs _ := .unit
  outputs _ := .unit
  needs _ := ∅
  charges _ := {()}

def raw (n j : Nat) : Circuit sig .unit .unit := .box (n,j)

def node (n i : Nat) : Circuit sig .unit .unit := .box (n, i % (n + 1))

variable {I : Type} (size : I → Nat)
abbrev Index := Σ i : I, Fin (size i + 1)

def catalog (j : Index size) : Relator sig where
  inputs := .unit
  outputs := .unit
  left := node (size j.1) j.2.val
  right := node (size j.1) (j.2.val + 1)
  extra := ∅
  balanced := rfl

abbrev Walk {a b} (x y : Circuit sig a b) :=
  RewriteTrack (relators := rules (catalog size)) x y

def pos (n : Nat) : {a b : Port sig} → Circuit sig a b → Int
  | _, _, .box (m, i) => if n = m then (i : Int) else 0
  | _, _, _ => 0

def advance (n : Nat) {a b} {x y : Circuit sig a b}
    (s : Step (rules (catalog size)) x y) : Int := by
  cases s with
  | root r =>
    cases r with
    | rule label =>
      cases label with
      | inl j => exact if n = size j.1 then 1 else 0
      | inr => exact 0
  | _ => exact 0

def turns (n : Nat) {a b} : {x y : Circuit sig a b} → Walk size x y → Int
  | _, _, .refl _ => 0
  | _, _, .step s => advance size n s
  | _, _, .comp p q => turns n p + turns n q
  | _, _, .inv p => -turns n p

def len {a b} : {x y : Circuit sig a b} → Walk size x y → Nat
  | _, _, .refl _ => 0
  | _, _, .step _ => 1
  | _, _, .comp p q => len p + len q
  | _, _, .inv p => len p

variable {a b : Port sig} {x y : Circuit sig a b}

theorem step_value (n : Nat) (s : Step (rules (catalog size)) x y) :
    -1 ≤ advance size n s ∧ advance size n s ≤ 1 ∧
    pos n x + advance size n s ≡ pos n y [ZMOD ((n + 1 : Nat) : Int)] := by
  cases s with
  | root r =>
    cases r with
    | rule label =>
      cases label with
      | inr w => cases w; exact ⟨show (-1 : Int) ≤ 0 by decide, show (0 : Int) ≤ 1 by decide, Int.ModEq.refl _⟩
      | inl j =>
        change -1 ≤ (if n = size j.1 then (1 : Int) else 0) ∧
          (if n = size j.1 then (1 : Int) else 0) ≤ 1 ∧
          pos n (node (size j.1) j.2.val) + (if n = size j.1 then 1 else 0) ≡
            pos n (node (size j.1) (j.2.val + 1)) [ZMOD ((n + 1 : Nat) : Int)]
        by_cases h : n = size j.1
        · subst n
          simp only [node, pos, if_true, Nat.mod_eq_of_lt j.2.isLt]
          refine ⟨by decide, le_rfl, ?_⟩
          rw [← Nat.cast_one (R := Int), ← Nat.cast_add]
          exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm
        · simp [node, pos, h, Int.ModEq]
  | _ => exact ⟨show (-1 : Int) ≤ 0 by decide, show (0 : Int) ≤ 1 by decide, Int.ModEq.refl _⟩

theorem path_value (n : Nat) (p : Walk size x y) :
    -(len size p : Int) ≤ turns size n p ∧ turns size n p ≤ len size p ∧
    pos n x + turns size n p ≡ pos n y [ZMOD ((n + 1 : Nat) : Int)] := by
  induction p with
  | refl => exact ⟨le_rfl, le_rfl, by rw [turns, add_zero]⟩
  | step s => exact step_value size n s
  | comp p q ih jh =>
    simp only [len, turns, Nat.cast_add]
    refine ⟨by omega, by omega, ?_⟩
    rw [← add_assoc]
    exact (ih.2.2.add_right _).trans jh.2.2
  | inv p ih =>
    simp only [len, turns]
    refine ⟨by omega, by omega, ?_⟩
    simpa only [add_neg_cancel_right] using ih.2.2.symm.add_right (-turns size n p)

theorem short_equal (n : Nat) (p q : Walk size x y) (short : len size p + len size q ≤ n) :
    turns size n p = turns size n q := by
  have hp := path_value size n p
  have hq := path_value size n q
  have d := (hp.2.2.trans hq.2.2.symm).add_left_cancel' (pos n x)
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d.dvd (by omega)
  omega


def Bounded (P : HigherBasis (rules (catalog size))) (k : Nat) : Prop :=
  ∀ {a b : Port sig} {x y : Circuit sig a b} {p q : Walk size x y},
    P.Generator p q → len size p ≤ k ∧ len size q ≤ k

def Complete (P : HigherBasis (rules (catalog size))) : Prop :=
  ∀ {a b : Port sig} {x y : Circuit sig a b} (p q : Walk size x y),
    Nonempty (PresentedCell P p q)

theorem invariant {P : HigherBasis (rules (catalog size))} {k : Nat}
    (h : Bounded size P k) (n : Nat) (big : 2 * k ≤ n)
    {p q : Walk size x y} (c : PresentedCell P p q) : turns size n p = turns size n q := by
  induction c with
  | generator g =>
    have bounds := h g
    exact short_equal size n _ _ (by omega)
  | _ => first | omega | simp only [turns]; omega

def around (i : I) : (t : Nat) → t ≤ size i + 1 →
    Walk size (node (size i) 0) (node (size i) t)
  | 0, _ => .refl _
  | t + 1, h =>
    .comp (around i t (by omega))
      (.step (.root (.rule (relators := rules (catalog size)) (.inl ⟨i, t, h⟩))))

theorem around_value (i : I) (t : Nat) (h : t ≤ size i + 1) :
    turns size (size i) (around size i t h) = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change turns size (size i) (around size i t (by omega)) +
      (if size i = size i then 1 else 0) = _
    rw [ih, if_pos rfl, Nat.cast_succ]

theorem obstruction (i : I) (P : HigherBasis (rules (catalog size))) (k : Nat)
    (h : Bounded size P k) (big : 2 * k ≤ size i) : ¬ Complete size P := by
  intro all
  have z : node (size i) (size i + 1) = node (size i) 0 := by
    exact congrArg (raw (size i))
      ((Nat.mod_self (size i + 1)).trans (Nat.zero_mod _).symm)
  have other : ∃ p : Walk size (node (size i) 0) (node (size i) (size i + 1)),
      turns size (size i) p = 0 := by
    rw [z]
    exact ⟨.refl _, rfl⟩
  obtain ⟨p, hp⟩ := other
  obtain ⟨cell⟩ := all (around size i (size i + 1) le_rfl) p
  have eq := invariant size h _ big cell
  rw [around_value, hp] at eq
  omega

theorem fixed_catalogue (P : HigherBasis (rules (catalog id))) (k : Nat)
    (h : Bounded id P k) : ¬ Complete id P :=
  obstruction id (2 * k) P k h le_rfl

theorem finite_catalogue (k : Nat)
    (P : HigherBasis (rules (catalog (fun _ : Unit => 2 * k))))
    (h : Bounded (fun _ : Unit => 2 * k) P k) : ¬ Complete (fun _ : Unit => 2 * k) P :=
  obstruction _ () P k h le_rfl

end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles
