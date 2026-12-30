module

public import Foundation.Logic.Polygraph.ResearchInteraction
public import Foundation.Crypto.Logic.Polygraph.ResearchGuardPareto

/-!
# Transfer of the wheel frontier across interactions

A coordinate records which of two parallel proof paths has been chosen.
A primitive change carries the actual higher comparison, charged at its
own width and named support. A global implementation may synchronize
changes or maintain additional state.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel.Batch
open Foundation.Logic.Polygraph
open Foundation.Logic.Polygraph.Interaction

variable {ι G X : Type} [DecidableEq G] (B : Batch ι G)

structure Change (m : Nat) (x y : Bool) where
  source : x = false
  target : y = true
  cell : Cell (first m) (back m)

def component (i : ι) : System G Bool where
  Edge := Change (B.size i)
  needs e := if () ∈ PresentedCell.support e.cell then {B.guard i} else ∅
  width e := width e.cell

variable {A : Finset G} {k : Nat}

/-- Even a long walk between different choices contains a charged cell.
Return one such cell, including the budget proofs. -/
def extract (i : ι) : {x y : Bool} → (B.component i).Run A k x y → x ≠ y →
    {c : Cell (first (B.size i)) (back (B.size i)) //
      (() ∈ PresentedCell.support c → B.guard i ∈ A) ∧ width c ≤ k}
  | _, _, .refl _, ne => False.elim (ne rfl)
  | _, _, .step e, _ => by
    refine ⟨e.val.cell, ?_, e.property.2⟩
    intro mem
    apply e.property.1
    change B.guard i ∈ (if () ∈ PresentedCell.support e.val.cell then {B.guard i} else ∅)
    simp [mem]
  | x, _, .comp (b := z) p q, ne =>
    if h : x = z then extract i q (h ▸ ne) else extract i p h
  | _, _, .inv p, ne => extract i p (Ne.symm ne)

variable [DecidableEq ι]
variable {W : System G X} (v : View X (fun _ : ι => Bool))

def beginAt := v.pack (fun _ => false)
def endAt := v.pack (fun i => decide (i ∈ B.tasks))

variable (C : Checks W B.component v)

/-- Assemble an existing family of cells, with no budget increase. -/
def implement (c : B.Proof (fun _ => basis)) : W.Run (B.used c) (B.peak c)
    (beginAt v) (B.endAt v) := by
  apply C.assemble
  intro i
  unfold beginAt endAt
  rw [v.read_pack, v.read_pack]
  by_cases mem : i ∈ B.tasks
  · rw [decide_eq_true mem]
    refine .step ⟨⟨rfl, rfl, c i⟩, ?_, ?_⟩
    · change (if () ∈ PresentedCell.support (c i) then {B.guard i} else ∅) ⊆ B.used c
      split
      · rename_i h
        exact Finset.singleton_subset_iff.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem, h⟩, rfl⟩)
      · exact Finset.empty_subset _
    · exact Finset.le_sup (f := fun j => width (c j)) mem
  · rw [decide_eq_false mem]
    exact .refl _

def recover (p : W.Run A k (beginAt v) (B.endAt v)) :
    {c : B.Proof (fun _ => basis) // B.used c ⊆ A ∧ B.peak c ≤ k} := by
  have get (i : ι) (mem : i ∈ B.tasks) :
      {c : Cell (first (B.size i)) (back (B.size i)) //
        (() ∈ PresentedCell.support c → B.guard i ∈ A) ∧ width c ≤ k} := by
    apply B.extract i (C.split p i)
    unfold beginAt endAt
    rw [v.read_pack, v.read_pack, decide_eq_true mem]
    decide
  let c : B.Proof (fun _ => basis) :=
    fun i => if h : i ∈ B.tasks then (get i h).val else direct (B.size i)
  refine ⟨c, ?_, Finset.sup_le_iff.mpr ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨mem, used⟩ := Finset.mem_filter.mp hi
    apply (get i mem).property.1
    simpa only [c, dif_pos mem] using used
  · intro i mem
    simpa only [c, dif_pos mem] using (get i mem).property.2

def GlobalFits (W : System G X) (b k : Nat) : Prop :=
  ∃ A : Finset G, A.card ≤ b ∧ W.Reach A k (beginAt v) (B.endAt v)

include C

theorem global_named (allowed : Finset G) (cap : Nat) :
    W.Reach allowed cap (beginAt v) (B.endAt v) ↔ B.Allows allowed cap := by
  constructor
  · rintro ⟨p⟩
    exact ⟨_, (B.recover v C p).property⟩
  · rintro ⟨c, sub, le⟩
    exact ⟨System.widen sub le (B.implement v C c)⟩

theorem global_fits (b k : Nat) :
    B.GlobalFits v W b k ↔ B.Fits b k := by
  unfold GlobalFits
  simp only [B.global_named v C, B.fits_by_names]

theorem global_frontier (b k : Nat) :
    (b,k) ∈ B.frontier ↔ Pareto (B.GlobalFits v W) b k := by
  have e : B.GlobalFits v W = B.Fits :=
    funext fun a => funext fun j => propext (B.global_fits v C a j)
  rw [e, B.mem_frontier]

theorem global_best (b k : Nat) :
    B.bestWidth b ≤ k ↔ B.GlobalFits v W b k :=
  (B.bestWidth_iff b k).trans (B.global_fits v C b k).symm

/-- The independent optimizer now emits a global run at the optimum. -/
def compileOptimal (b : Nat) :
    Σ A : Finset G, {_p : W.Run A (B.bestWidth b) (beginAt v) (B.endAt v) // A.card ≤ b} :=
  ⟨B.used (B.optimize b),
    System.widen (Finset.Subset.refl _) (B.optimal b).2.1.le
      (B.implement v C (B.optimize b)), (B.optimal b).1⟩

end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel.Batch
