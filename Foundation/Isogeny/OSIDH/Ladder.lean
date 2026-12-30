module

public import Foundation.Isogeny.OSIDH.Corner
public import Foundation.Isogeny.CSIDH.Action

/-!
# Horizontal ladders with forgotten orientation

Rows in both directions contain only j-invariants. The one-step transmission
algorithm gets the new endpoint and the old row. It computes one corner per entry.
-/

@[expose] public section

namespace OSIDH

open scoped Classical
noncomputable section

variable {K G E : Type} [Field K] [CommGroup G] [MulAction G E] {d : ℕ}

/-- Modular correspondences specialized at their first input. -/
abbrev Equations (d : ℕ) (K : Type) [Field K] := Fin d → K → Polynomial K

/-- The Boolean flag selects the conjugate ideal. -/
def direction (g : G) (negative : Bool) := if negative then g⁻¹ else g

/-- Curve information available for key generation. Only `equations` is used for
propagating public directions. -/
structure Graph (G E K : Type) [Field K] [CommGroup G] [MulAction G E] (d : ℕ) where
  /-- Oriented terminal curve of the public descending chain. -/
  base : E
  /-- Classes of the chosen primes in the terminal order. -/
  prime : Fin d → G
  /-- Forget the orientation. Injectivity is not required. -/
  j : E → K
  /-- Specialized modular polynomials. -/
  equations : Equations d K
  /-- Each horizontal step satisfies its modular equation. -/
  edge : ∀ i b x, (equations i (j x)).IsRoot (j (direction (prime i) b • x))
  /-- The two specializations used for honest transverse steps have linear gcd. -/
  transverse : ∀ i h, i ≠ h → ∀ b c x, (EuclideanDomain.gcd
    (equations h (j (direction (prime i) b • x)))
    (equations i (j (direction (prime h) c • x)))).natDegree = 1

/-- Push one ordered list of invariants across a single edge. -/
def push (φ : Equations d K) (i h : Fin d) : K → List K → Option (List K)
  | _, [] => some []
  | y, z :: zs => do
    let w ← corner (φ h y) (φ i z)
    let tail ← push φ i h w zs
    return w :: tail

namespace Graph

variable (A : Graph G E K d)

/-- The class of one horizontal step. -/
def stride (i : Fin d) (b : Bool) := direction (A.prime i) b

/-- A public row excludes the common center. -/
def row (i : Fin d) (b : Bool) : ℕ → E → List K
  | 0, _ => []
  | n + 1, x =>
    let y := A.stride i b • x
    A.j y :: row i b n y

theorem row_length (i : Fin d) (b : Bool) (n : ℕ) (x : E) : (A.row i b n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [row, ih]

theorem row_take (i : Fin d) (b : Bool) (n k : ℕ) (x : E) (h : k ≤ n) :
    (A.row i b n x).take k = A.row i b k x := by
  induction n generalizing k x with
  | zero => simp [show k = 0 by omega, row]
  | succ n ih =>
    cases k with
    | zero => simp [row]
    | succ k => simp [row, ih k _ (Nat.le_of_succ_le_succ h)]

/-- The missing corner is the projection of either order of the two ideal steps. -/
theorem square (i h : Fin d) (ne : i ≠ h) (b c : Bool) (x : E) :
    corner (A.equations h (A.j (A.stride i b • x)))
      (A.equations i (A.j (A.stride h c • x))) =
      some (A.j (A.stride i b • A.stride h c • x)) := by
  apply corner_iff.mpr
  refine ⟨A.transverse i h ne b c x, ?_, A.edge i b _⟩
  rw [← mul_smul, mul_comm, mul_smul]
  exact A.edge h c _

/-- Propagation recreates the entire shifted row, preserving its orientation. -/
theorem pushed (i h : Fin d) (ne : i ≠ h) (b c : Bool) (x : E) (n : ℕ) :
    push A.equations i h (A.j (A.stride i b • x)) (A.row h c n x) =
      some (A.row h c n (A.stride i b • x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have eq : A.stride h c • A.stride i b • x = A.stride i b • A.stride h c • x := by
      rw [← mul_smul, mul_comm, mul_smul]
    simp [row, push, A.square i h ne b c x, eq, ih]

end Graph
end
end OSIDH
