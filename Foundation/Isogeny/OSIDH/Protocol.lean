module

public import Foundation.Isogeny.OSIDH.Ladder

/-!
# The refined OSIDH protocol

At each index read the selected prefix, advance the center, and push both
directions for every remaining prime. Neither the input type of `derive` nor
its body contains oriented curves or the peer's descending chain.
-/

@[expose] public section

namespace OSIDH

open CSIDH
noncomputable section

variable {d r : ℕ} {K : Type} [Field K]

/-- The only party-specific data transmitted on the wire. -/
structure Public (d : ℕ) (K : Type) where
  /-- The final j-invariant. -/
  center : K
  /-- Positive and negative horizontal chains, one pair per degree. -/
  rows : Fin d → Bool → List K

/-- A failed polynomial computation is remembered until that row is read. -/
structure State (d : ℕ) (K : Type) where
  /-- Current invariant. -/
  center : K
  /-- A row is unavailable if one of its squares fails. -/
  rows : Fin d → Bool → Option (List K)

/-- Initialize the receiver with just the transmitted data. -/
def Public.start (w : Public d K) : State d K :=
  ⟨w.center, fun i b => some (w.rows i b)⟩

/-- Advance one step and propagate only needed rows, discarding old state. -/
def State.next (S : State d K) (φ : Equations d K) (i : Fin d) (rest : List (Fin d))
    (y : K) : State d K :=
  ⟨y, fun h c => if h ∈ rest then (S.rows h c).bind (push φ i h y) else none⟩

/-- Process a selected prefix of the current chain. -/
def follow (φ : Equations d K) (i : Fin d) (rest : List (Fin d)) :
    List K → State d K → State d K
  | [], S => S
  | y :: ys, S => follow φ i rest ys (S.next φ i rest y)

/-- Use the secret exponent at each index and fail on a missing or short row. -/
def run (φ : Equations d K) (s : Secret d r) : List (Fin d) → State d K → Option K
  | [], S => some S.center
  | i :: rest, S =>
    let z := exponent s i
    (S.rows i (decide (z < 0))).bind fun xs =>
      if z.natAbs ≤ xs.length then run φ s rest (follow φ i rest (xs.take z.natAbs) S)
      else none

/-- Derive the final invariant directly from an unoriented public key. -/
def derive (φ : Equations d K) (s : Secret d r) (w : Public d K) :=
  run φ s (List.finRange d) w.start

namespace Graph

variable {G E : Type} [CommGroup G] [MulAction G E] (A : Graph G E K d)

/-- Publish the complete ordered pair of radius-r rows at each degree. -/
def publish (r : ℕ) (x : E) : Public d K :=
  ⟨A.j x, fun i b => A.row i b r x⟩

/-- Secret action followed by removal of the orientation. -/
def key (s : Secret d r) := A.publish r (classOf A.prime s • A.base)

/-- Correct center and all future horizontal rows. -/
def Represents (r : ℕ) (S : State d K) (x : E) (rest : List (Fin d)) :=
  S.center = A.j x ∧ ∀ i ∈ rest, ∀ b, S.rows i b = some (A.row i b r x)

theorem next {S : State d K} {x : E} {rest : List (Fin d)} {i : Fin d}
    (h : A.Represents r S x rest) (ne : i ∉ rest) (b : Bool) :
    A.Represents r (S.next A.equations i rest (A.j (A.stride i b • x)))
      (A.stride i b • x) rest := by
  refine ⟨rfl, ?_⟩
  intro j hj c
  have diff : i ≠ j := fun eq => ne (eq.symm ▸ hj)
  simp [State.next, hj, h.2 j hj, A.pushed i j diff]

theorem followed {S : State d K} {x : E} {rest : List (Fin d)} {i : Fin d}
    (h : A.Represents r S x rest) (ne : i ∉ rest) (b : Bool) (k : ℕ) :
    A.Represents r (follow A.equations i rest (A.row i b k x) S)
      (A.stride i b ^ k • x) rest := by
  induction k generalizing S x with
  | zero => simpa [follow, row] using h
  | succ k ih =>
    rw [row, follow, pow_succ, mul_smul]
    exact ih (A.next h ne b)

theorem signed (i : Fin d) (z : ℤ) :
    A.stride i (decide (z < 0)) ^ z.natAbs = A.prime i ^ z := by
  cases z with
  | ofNat n =>
    have he : ¬Int.ofNat n < 0 := not_lt.mpr (Int.natCast_nonneg n)
    simp only [he, decide_false, stride, direction, Bool.false_eq_true, ↓reduceIte]
    simp
  | negSucc n => simp [stride, direction, zpow_negSucc, inv_pow]

theorem run_eq (s : Secret d r) {S : State d K} {x : E} {idx : List (Fin d)}
    (h : A.Represents r S x idx) (clean : idx.Nodup) :
    run A.equations s idx S =
      some (A.j (((idx.map fun i => A.prime i ^ exponent s i).prod) • x)) := by
  induction idx generalizing x S with
  | nil => simp [run, h.1]
  | cons i rest ih =>
    obtain ⟨ne, nodup⟩ := List.nodup_cons.mp clean
    have tail : A.Represents r S x rest :=
      ⟨h.1, fun j hj => h.2 j (List.mem_cons_of_mem _ hj)⟩
    have lim : (exponent s i).natAbs ≤ r := by
      have := exponent_bounds s i
      omega
    simp only [run, h.2 i List.mem_cons_self, Option.bind_some,
      row_length, lim, ↓reduceIte, A.row_take _ _ _ _ _ lim]
    have f := A.followed tail ne (decide (exponent s i < 0)) (exponent s i).natAbs
    rw [A.signed] at f
    rw [ih f nodup, List.map_cons, List.prod_cons, ← mul_smul, mul_comm]

theorem derive_eq (s : Secret d r) (x : E) :
    derive A.equations s (A.publish r x) = some (A.j (classOf A.prime s • x)) :=
  A.run_eq s ⟨rfl, fun _ _ _ => rfl⟩ (List.nodup_finRange d)

theorem shared (s t : Secret d r) :
    derive A.equations s (A.key t) =
      some (A.j ((classOf A.prime s * classOf A.prime t) • A.base)) := by
  rw [key, derive_eq, mul_smul]

theorem correct (s t : Secret d r) :
    ∃ j, derive A.equations s (A.key t) = some j ∧ derive A.equations t (A.key s) = some j := by
  rw [shared, shared, mul_comm (classOf A.prime t)]
  exact ⟨_, rfl, rfl⟩

end Graph
end
end OSIDH
