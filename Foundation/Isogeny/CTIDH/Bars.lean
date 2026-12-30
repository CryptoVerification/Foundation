module

public import Foundation.Probability.Events
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange

/-!
# CTIDH unsigned magnitudes from a fixed-weight string

A true bit is a separator. The leading and intervening runs of false bits
encode the exponents. Unused budget remains after the last separator.
-/

@[expose] public section

namespace CTIDH

variable {n m : ℕ}

/-- Width n and one-norm at most m, before assigning signs. -/
abbrev Magnitude (n m : ℕ) := {v : Fin n → ℕ // ∑ i, v i ≤ m}

/-- The sorted bottom bits of n marked and m unmarked words. -/
abbrev Mask (n m : ℕ) :=
  {v : Fin (n + m) → Bool // (List.ofFn v).count true = n ∧ (List.ofFn v).count false = m}

namespace Bars

/-- Count unmarked entries until the next separator. -/
def read : List Bool → ℕ → List ℕ
  | [], _ => []
  | true :: w, k => k :: read w 0
  | false :: w, k => read w (k + 1)

/-- Emit a separator after each coordinate, padding on the right. -/
def write : List ℕ → ℕ → List Bool
  | [], m => List.replicate m false
  | a :: v, m => List.replicate a false ++ true :: write v (m - a)

theorem read_length (w : List Bool) (k : ℕ) :
    (read w k).length = w.count true := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih => cases b <;> simp [read, ih]

theorem read_sum (w : List Bool) (k : ℕ) :
    (read w k).sum ≤ w.count false + k := by
  induction w generalizing k with
  | nil => simp [read]
  | cons b w ih =>
    cases b
    · simpa [read, Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)
    · simp [read]
      have := ih 0
      omega

theorem write_count (v : List ℕ) (m : ℕ) (h : v.sum ≤ m) :
    (write v m).count true = v.length ∧ (write v m).count false = m := by
  induction v generalizing m with
  | nil => simp [write, List.count_replicate]
  | cons a v ih =>
    rw [List.sum_cons] at h
    obtain ⟨e, f⟩ := ih (m - a) (by omega)
    simp [write, e, f, List.count_replicate]
    omega

theorem write_length (v : List ℕ) (m : ℕ) (h : v.sum ≤ m) :
    (write v m).length = v.length + m := by
  induction v generalizing m with
  | nil => simp [write]
  | cons a v ih =>
    rw [List.sum_cons] at h
    simp [write, ih (m - a) (by omega)]
    omega

theorem write_read (w : List Bool) (k : ℕ) :
    write (read w k) (w.count false + k) = List.replicate k false ++ w := by
  induction w generalizing k with
  | nil => simp [read, write]
  | cons b w ih =>
    cases b
    · rw [read, List.count_cons_self, Nat.add_assoc, Nat.add_comm 1, ih,
        List.replicate_add, List.append_assoc]
      rfl
    · have e := ih 0
      simp at e
      simp [read, write, e]

private theorem skip (a k : ℕ) (w : List Bool) :
    read (List.replicate a false ++ w) k = read w (k + a) := by
  induction a generalizing k with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, read, ih]
    congr 1
    omega

theorem read_write (v : List ℕ) (m : ℕ) : read (write v m) 0 = v := by
  induction v generalizing m with
  | nil => simpa [write, read] using skip m 0 []
  | cons a v ih => simp [write, skip, read, ih]

/-- Reindex a list at its certified length. -/
def tuple {X : Type} (xs : List X) (h : xs.length = n) (i : Fin n) : X :=
  xs.get (Fin.cast h.symm i)

theorem ofFn_tuple {X : Type} (xs : List X) (h : xs.length = n) :
    List.ofFn (tuple xs h) = xs := by
  subst n
  exact List.ofFn_get xs

/-- Decode a fixed-weight mask into one batch of unsigned exponents. -/
def decode (w : Mask n m) : Magnitude n m :=
  let h := (read_length (List.ofFn w.val) 0).trans w.property.1
  ⟨tuple _ h, by
    rw [← List.sum_ofFn, ofFn_tuple]
    simpa [w.property.2] using read_sum (List.ofFn w.val) 0⟩

/-- Canonical fixed-weight representation, with exactly one padding run. -/
def encode (v : Magnitude n m) : Mask n m :=
  let xs := List.ofFn v.val
  let bound : xs.sum ≤ m := by simpa [xs, List.sum_ofFn] using v.property
  let h : (write xs m).length = n + m := by rw [write_length xs m bound, List.length_ofFn]
  ⟨tuple _ h, by
    rw [ofFn_tuple]
    simpa [xs] using write_count xs m bound⟩

/-- No multiplicity bias in the magnitude conversion. -/
def equiv (n m : ℕ) : Mask n m ≃ Magnitude n m where
  toFun := decode
  invFun := encode
  left_inv w := by
    apply Subtype.ext
    apply List.ofFn_injective
    unfold encode decode
    dsimp only
    rw [ofFn_tuple, ofFn_tuple]
    simpa [w.property.2] using write_read (List.ofFn w.val) 0
  right_inv v := by
    apply Subtype.ext
    apply List.ofFn_injective
    unfold decode encode
    dsimp only
    rw [ofFn_tuple, ofFn_tuple, read_write]

end Bars

instance : Nonempty (Magnitude n m) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Nonempty (Mask n m) := ⟨(Bars.equiv n m).symm (Classical.choice inferInstance)⟩
noncomputable instance : Fintype (Magnitude n m) := Fintype.ofEquiv _ (Bars.equiv n m)

end CTIDH
