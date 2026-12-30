module

public import Foundation.Isogeny.CRS.Curves
public import Foundation.Isogeny.CSIDH.Game

/-!
# Mixed Elkies and Vélu walks

Algorithms 8 and 9 of De Feo, Kieffer and Smith allow a different radius for each
degree. A one-sided Vélu coordinate uses a nonnegative interval, while the two
symmetric modes retain both eigenvalues.
-/

@[expose] public section

namespace CRS

/-- The three tables of allowed directions. -/
inductive Method where
  /-- Elkies in either direction. -/
  | ee
  /-- Vélu in either direction. -/
  | vv
  /-- Vélu in the selected direction only. -/
  | ve
  deriving DecidableEq

/-- Public data of one walk coordinate. -/
structure Row where
  /-- Walk algorithms and orientation. -/
  method : Method
  /-- Isogeny degree. -/
  l : ℕ
  /-- First Frobenius eigenvalue modulo the degree. -/
  a : ℕ
  /-- Second Frobenius eigenvalue modulo the degree. -/
  b : ℕ
  /-- Exponent radius. -/
  radius : ℕ
  /-- Extension degree for Vélu, or zero for Elkies. -/
  extension : ℕ

namespace Row

/-- The public data certify a split prime and record the available torsion. -/
def Valid (r : Row) (P : Parameters) : Prop :=
  r.l.Prime ∧ (r.l : ℤ) ∣ (r.a : ℤ) + r.b - 2 * P.u ∧
    (r.l : ℤ) ∣ (r.a : ℤ) * r.b - P.p ∧ Int.gcd r.l ((r.a : ℤ) - r.b) = 1 ∧
    (r.method ≠ .ee → 0 < r.extension ∧ r.a ^ (2 * r.extension) % r.l = 1) ∧
    (r.method = .vv → r.b ^ (2 * r.extension) % r.l = 1)

instance (r : Row) (P : Parameters) : Decidable (r.Valid P) := by unfold Valid; infer_instance

/-- Recover the certified split data. -/
def split (r : Row) {P : Parameters} (h : r.Valid P) : Split P :=
  ⟨r.l, r.a, r.b, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Number of negative coordinates. -/
def offset (r : Row) := if r.method = .ve then 0 else r.radius

/-- Index set for this coordinate. -/
abbrev Index (r : Row) := Fin (r.radius + r.offset + 1)

/-- Signed value in the walk. -/
def exponent (r : Row) (i : r.Index) : ℤ := (i.val : ℤ) - r.offset

theorem bounds (r : Row) (i : r.Index) :
    -(r.offset : ℤ) ≤ r.exponent i ∧ r.exponent i ≤ r.radius := by
  unfold exponent
  have := i.isLt
  omega

theorem one_way (r : Row) (h : r.method = .ve) (i : r.Index) :
    0 ≤ r.exponent i := by simp [exponent, offset, h]

end Row

/-- The ordinary isogeny graph, with an externally specified endomorphism order check. -/
structure Graph (P : Parameters) where
  /-- Which admissible j-invariants have the prescribed endomorphism ring. -/
  member : ZMod P.p → Prop
  /-- Public keys have the specified ordinary trace up to quadratic twist. -/
  ordinary : ∀ j, member j → P.Valid j
  /-- Public starting invariant. -/
  start : ZMod P.p
  /-- The starting invariant lies on the graph. -/
  initial : member start
  /-- Ordered walk table. -/
  rows : List Row
  /-- Every row has checked Frobenius and degree data. -/
  checked : ∀ r ∈ rows, r.Valid P

namespace Graph

open Foundation.Probability
open scoped Classical
noncomputable section

variable {P : Parameters} (V : Graph P)

/-- The vertices of the chosen endomorphism order. -/
abbrev Vertex := {j : ZMod P.p // V.member j}

instance : Fintype V.Vertex := inferInstanceAs (Fintype {j : ZMod P.p // V.member j})

/-- The base curve. -/
def base : V.Vertex := ⟨V.start, V.initial⟩

instance : Nonempty V.Vertex := ⟨V.base⟩

/-- The actual short Weierstrass model used at the start of a walk. -/
def model (x : V.Vertex) := P.curve x.val (P.select x.val)

instance (x : V.Vertex) : (V.model x).IsElliptic :=
  P.elliptic (V.ordinary x.val x.property).1 (V.ordinary x.val x.property).2.1 (P.select_ne _)

theorem recover (x : V.Vertex) : (V.model x).j = x.val :=
  @Parameters.invariant P x.val (P.select x.val)
    (inferInstanceAs (V.model x).IsElliptic)

theorem ordinary_trace (x : V.Vertex) :
    P.trace x.val (P.select x.val) = 2 * P.u ∧ ¬(P.p : ℤ) ∣ P.trace x.val (P.select x.val) := by
  rw [P.selected (V.ordinary x.val x.property)]
  exact ⟨rfl, P.ordinary⟩

/-- An index in the public walk table. -/
abbrev Index := Fin V.rows.length

/-- The two ideal classes of an indexed row. -/
def pair (i : V.Index) := (V.rows.get i).split (V.checked _ (V.rows.get_mem i))

/-- Different coordinates have different lengths and lower bounds. -/
abbrev Secret := (i : V.Index) → (V.rows.get i).Index

/-- The exponent-vector sampler. -/
def sample := uniform V.Secret

theorem cardinality :
    Fintype.card V.Secret = ∏ i : V.Index, ((V.rows.get i).radius + (V.rows.get i).offset + 1) := by
  rw [Fintype.card_pi]
  simp only [Row.Index, Fintype.card_fin]

/-- Product in the actual ideal class group of the chosen order. -/
def classOf (s : V.Secret) :=
  ((List.finRange V.rows.length).map fun i =>
    (V.pair i).forward ^ (V.rows.get i).exponent (s i)).prod

/-- Class distribution obtained by running the key sampler. -/
def distribution := V.sample.map V.classOf

end
end Graph
end CRS
