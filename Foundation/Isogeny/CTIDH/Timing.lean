module

public import Foundation.Isogeny.CTIDH.Coin
public import Foundation.Isogeny.CTIDH.Game

/-!
# Exact public schedule law for independent atomic blocks

Each row records the number of failures preceding each required success.
The normalized law on finite rows accounts for every waiting time. Stopped
rows are padded with inactive flags when the batch traces are merged.
-/

@[expose] public section

open scoped ENNReal

namespace CTIDH.Timing
noncomputable section

/-- Draw independently from a finite family of possibly countable PMFs. -/
def collect : {n : ℕ} → {α : Fin n → Type} →
    ((i : Fin n) → PMF (α i)) → PMF ((i : Fin n) → α i)
  | 0, _, _ => PMF.pure (fun i => Fin.elim0 i)
  | n + 1, α, p =>
    (p 0).bind fun x => (collect (n := n) (α := fun i => α i.succ) (fun i => p i.succ)).map
      fun tail => Fin.cons x tail

theorem collect_mass {n : ℕ} {α : Fin n → Type} (p : ∀ i, PMF (α i)) (v : ∀ i, α i) :
    collect p v = ∏ i, p i (v i) := by
  classical
  induction n with
  | zero =>
    have h : v = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    simp [collect, h]
  | succ n ih =>
    let rest := fun i : Fin n => p i.succ
    have he (x : α 0) (u : ∀ i : Fin n, α i.succ) :
        v = Fin.cons x u ↔ v 0 = x ∧ Fin.tail v = u := by
      constructor
      · intro h
        rw [h]
        simp
      · rintro ⟨rfl, rfl⟩
        exact (Fin.cons_self_tail v).symm
    rw [collect, PMF.bind_apply, tsum_eq_single (v 0), Fin.prod_univ_succ]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail v)]
      · simp [ih, Fin.tail]
      · intro u ne
        simp [he, Ne.symm ne]
    · intro x ne
      simp [PMF.map_apply, he, Ne.symm ne]

/-- Ideal flag law with a positive chance of success. -/
abbrev Clock := {q : PMF Bool // q true ≠ 0}

/-- Exactly k failures followed by one success. The geometric sum proves
normalization, hence termination with probability one. -/
def wait (q : Clock) : PMF ℕ :=
  ⟨fun k => q.val false ^ k * q.val true, by
    have total : q.val false + q.val true = 1 := by
      simpa [tsum_fintype, Fintype.sum_bool, add_comm] using q.val.tsum_coe
    apply ENNReal.summable.hasSum_iff.mpr
    have sub : 1 - q.val false = q.val true := by
      rw [← total, ENNReal.add_sub_cancel_left (PMF.apply_ne_top _ _)]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, sub,
      ENNReal.inv_mul_cancel q.property (PMF.apply_ne_top _ _)]⟩

/-- Exact public clock for a batch whose smallest prime is p. -/
def clock (p : ℕ) [NeZero p] (hp : 1 < p) : Clock :=
  ⟨Coin.threshold (p - 1) p, by
    rw [Coin.threshold_mass (Nat.sub_le _ _), div_eq_mul_inv]
    exact mul_ne_zero (by exact_mod_cast (show p - 1 ≠ 0 by omega)) (by simp)⟩

/-- Number of failures before each required success. -/
abbrev Waits (L : Layout) := (i : Fin L.batches) → Fin (L.radius i) → ℕ

variable (L : Layout) (q : Fin L.batches → Clock)

/-- Independent ideal clocks for every slot of every batch. -/
def draws : PMF (Waits L) :=
  collect fun i => collect fun _ : Fin (L.radius i) => wait (q i)

theorem draws_mass (v : Waits L) :
    draws L q v = ∏ i, ∏ j, (q i).val false ^ (v i j) * (q i).val true := by
  simp only [draws, collect_mass]
  rfl

/-- Expand waits into failure flags separated by successes. -/
def expand (ks : List ℕ) : List Bool :=
  ks.flatMap (fun k => List.replicate k false ++ [true])

theorem expand_count (ks : List ℕ) : (expand ks).count true = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [expand, List.flatMap_cons, List.count_append]
    unfold expand at ih
    simp [List.count_replicate, ih, Nat.add_comm]

theorem pad (w : List Bool) {n : ℕ} (h : w.length ≤ n) :
    (List.range n).map (fun k => w[k]?.getD false) =
      w ++ List.replicate (n - w.length) false := by
  apply List.ext_getElem
  · simp
    omega
  intro i hi hj
  rw [List.getElem_map, List.getElem_range]
  by_cases he : i < w.length
  · rw [List.getElem?_eq_getElem he, List.getElem_append_left he]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem_append_right (by omega),
      List.getElem_replicate]
    rfl

/-- Merge one stopped flag sequence per batch, padding only inactive slots. -/
def merge (v : Waits L) : Tape L.batches :=
  let row := fun i => expand (List.ofFn (v i))
  let rounds := Finset.univ.sup (fun i => (row i).length)
  (List.range rounds).map fun k i => (row i)[k]?.getD false

theorem merge_count (v : Waits L) (i : Fin L.batches) :
    (merge L v).countP (fun f => f i) = L.radius i := by
  let row := fun i => expand (List.ofFn (v i))
  let rounds := Finset.univ.sup (fun i => (row i).length)
  have h : (row i).length ≤ rounds :=
    Finset.le_sup (f := fun j => (row j).length) (Finset.mem_univ i)
  have he : (merge L v).map (fun f => f i) =
      row i ++ List.replicate (rounds - (row i).length) false := by
    rw [merge, List.map_map]
    exact pad _ h
  have hm : (merge L v).countP (fun f => f i) =
      ((merge L v).map (fun f => f i)).count true := by
    simp [List.count_eq_countP, List.countP_map, Function.comp_def]
  rw [hm, he]
  simp [row, expand_count, List.count_replicate]

theorem complete (v : Waits L) : Schedule.Complete L.radius (merge L v) := by
  rw [Schedule.complete_iff]
  exact fun i => le_of_eq (merge_count L v i).symm

/-- The distribution of finite complete plans under independent clocks. -/
def plans (pick : L.Picks) : PMF L.Plan :=
  (draws L q).map fun v => ⟨pick, merge L v, complete L v⟩

/-- Three fresh flag sequences, for both public keys and derivation. -/
def sessions (pick : L.Picks) : PMF (Session L) :=
  (plans L q pick).bind fun a => (plans L q pick).bind fun b =>
    (plans L q pick).map fun z => ⟨a, b, z⟩

end
end CTIDH.Timing
