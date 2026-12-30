module

public import Foundation.Isogeny.SQIsign.Tower
public import Foundation.Isogeny.SQIsign.Arithmetic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Recovering the ordered factor of a polarized quotient

The binary tower fixes an additive comparison on geometric points. To
identify a curve one needs more than a group isomorphism. We state the
polarization and coordinate requirements for its first row explicitly.
The strict degree test then rules out the wrong component.
-/

@[expose] public section

namespace SQIsign.Arithmetic

open Kani
noncomputable section

variable {S : Suite} (R : Arithmetic S)

/-- The actual output of a surface computation before projecting to its first curve. -/
structure Product (x y : S.Curve) where
  /-- First output coefficient. -/
  first : S.Curve
  /-- Second output coefficient. -/
  second : S.Curve
  /-- Composite map on geometric points. -/
  push : R.Points x × R.Points y →+ R.Points first × R.Points second

/-- Kernel size of the restriction to the first input followed by the first projection. -/
def Product.size {R : Arithmetic S} {x y : S.Curve} (F : R.Product x y) :=
  Nat.card {c : R.Points x // (F.push (c, 0)).1 = 0}

/-- First-row degree laws for a polarized comparison in normalized coordinates.
The hypothesis on representatives is stronger than equality of j-invariants. -/
structure Row {a t u v : S.Curve}
    (E : R.Points a × R.Points t ≃+ R.Points u × R.Points v) where
  /-- Degree of the first entry. -/
  l : Nat
  /-- Degree of the second entry. -/
  r : Nat
  /-- The first row has polarization norm one. -/
  unit : l + r = 1
  /-- Degree zero is the zero map. -/
  zero : l = 0 → ∀ a, (E (a, 0)).1 = 0
  /-- A degree-one map is injective on points. -/
  injective : r = 1 → Function.Injective fun z => (E (0, z)).1
  /-- Normalization uses the same representative for the first factor. -/
  canonical : l = 1 → u = a

/-- In a group with arbitrary halves, one nonzero two-torsion point
suffices to distinguish every natural scalar from the identity. -/
theorem scalar_one {G : Type} [AddCommGroup G]
    (divide : Function.Surjective fun x : G => (2 : Nat) • x)
    (two : ∃ x : G, x ≠ 0 ∧ (2 : Nat) • x = 0)
    (n : Nat) (h : ∀ x : G, n • x = x) : n = 1 := by
  obtain ⟨P, ne, kill⟩ := two
  have faithful (k : Nat) (zero : ∀ x : G, k • x = 0) : k = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases pos : k = 0
      · exact pos
      have even : Even k := by
        by_contra no
        obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp no
        have atP := zero P
        rw [ha, add_smul, Nat.mul_comm, mul_smul, kill, smul_zero, one_smul, zero_add] at atP
        exact ne atP
      obtain ⟨a, ha⟩ := even
      have az := ih a (by omega) (fun x => by
        obtain ⟨y,rfl⟩ := divide x
        rw [← mul_smul, mul_two, ← ha, zero])
      omega
  cases n with
  | zero => exact (ne (by simpa using (h P).symm)).elim
  | succ n =>
    have hz := faithful n fun x => by
      have e := h x
      rwa [succ_nsmul, add_eq_right] at e
    omega

section Polarization

variable {a t u v : S.Curve}

/-- For a comparison preserving the product polarization, the inverse
column consists of the two dual maps. Record their local degree identities. -/
structure Polarized (E : R.Points a × R.Points t ≃+ R.Points u × R.Points v) where
  /-- Degree of the first entry. -/
  l : Nat
  /-- Degree of the other entry. -/
  r : Nat
  /-- A nontrivial binary layer in the first output. -/
  two : ∃ x : R.Points u, x ≠ 0 ∧ (2 : Nat) • x = 0
  /-- Left entry composed with its dual. -/
  left : ∀ z, (E ((E.symm (z, 0)).1, 0)).1 = l • z
  /-- Right entry composed with its dual. -/
  right : ∀ z, (E (0, (E.symm (z, 0)).2)).1 = r • z
  /-- Dual of the right entry composed with the entry. -/
  back : ∀ z, (E.symm ((E (0, z)).1, 0)).2 = r • z
  /-- Zero degree implies the zero homomorphism. -/
  zero : l = 0 → ∀ z, (E (z, 0)).1 = 0
  /-- Representatives of isomorphic curves are normalized identically. -/
  canonical : l = 1 → u = a

/-- Derive the degree sum and injectivity conditions used in factor selection. -/
def Polarized.row {E : R.Points a × R.Points t ≃+ R.Points u × R.Points v}
    (h : R.Polarized E) (divide : Function.Surjective fun x : R.Points u => (2 : Nat) • x) :
    R.Row E where
  l := h.l
  r := h.r
  unit := by
    apply scalar_one divide h.two
    intro z
    have eq : ((E.symm (z, 0)).1, (0 : R.Points t)) + (0, (E.symm (z, 0)).2) =
        E.symm (z, 0) := by ext <;> simp
    rw [add_smul, ← h.left, ← h.right, ← Prod.fst_add, ← map_add, eq, E.apply_symm_apply]
  zero := h.zero
  injective := by
    intro hr x y same
    have e := (h.back x).symm.trans (Eq.trans
      (congrArg (fun z => (E.symm (z, 0)).2) same) (h.back y))
    rwa [hr, one_smul, one_smul] at e
  canonical := h.canonical

end Polarization

variable {R} {x a y t : S.Curve} {q d : Nat}
    (K : Diamond (R.Points x) (R.Points a) (R.Points y) (R.Points t) q d)
    (F : R.Product x y)

theorem ordered (E : R.Points a × R.Points t ≃+ R.Points F.first × R.Points F.second)
    (fac : ∀ z, E (K.verify z) = F.push z) (row : R.Row E)
    (degree : Nat.card {c // K.α.map c = 0} = d)
    (short : F.size < d) : F.first = a := by
  have h := row.unit
  by_cases l : row.l = 1
  · exact row.canonical l
  have left := row.zero (by omega)
  have right := row.injective (by omega)
  have eq (c : R.Points x) : (F.push (c, 0)).1 = 0 ↔ K.α.map c = 0 := by
    have w : K.verify (c, 0) = (K.φ.map c, 0) + (0, -K.α.map c) := by
      simp [Diamond.verify]
    rw [← fac, w, map_add, Prod.fst_add, left, zero_add]
    constructor
    · intro z
      have e : -K.α.map c = 0 := right (z.trans (left 0).symm)
      simpa using e
    · intro z
      rw [z, neg_zero, left]
  have same : F.size = d := by
    refine Eq.trans (Nat.card_congr ?_) degree
    exact Equiv.subtypeEquivRight eq
  exact False.elim (short.ne same)


/-- A chain starting at the two padded pairs provided to the verification backend. -/
def Product.Chain (U : R.Points x × R.Points x) (V : R.Points y × R.Points y) :=
  Tower S.params.exponent F.push ((4 : Nat) • (U.1, V.1)) ((4 : Nat) • (U.2, V.2))

/-- Actual geometric diamonds of the public response precision. -/
structure Genuine : Prop where
  /-- First horizontal edge. -/
  first : R.edge K.φ
  /-- Second horizontal edge. -/
  second : R.edge K.ψ
  /-- First vertical edge. -/
  third : R.edge K.α
  /-- Second vertical edge. -/
  fourth : R.edge K.β
  /-- Response degree parity. -/
  odd : Odd q
  /-- First degree is strictly shorter. -/
  short : q < 2 ^ (S.params.exponent - 1)
  /-- Required complementary degrees. -/
  sum : q + d = 2 ^ S.params.exponent

/-- Local geometric obligations for a product implementation. No condition names
the coefficient expected from a call to the verifier. -/
structure Backend (R : Arithmetic S) where
  /-- Division over the algebraic closure. -/
  divide : ∀ a, Function.Surjective (fun z : R.Points a => (2 : Nat) • z)
  /-- Separable edges have geometric kernel size equal to their degree. -/
  degree : ∀ {x y : S.Curve} {d} (f : Edge (R.Points x) (R.Points y) d),
    R.edge f → Nat.card {c // f.map c = 0} = d
  /-- Maps computed by the surface backend with a chosen polarization. -/
  geometric : ∀ {x y}, R.Product x y → Prop
  /-- Successful execution on a presented kernel, with each layer checked locally. -/
  execute : ∀ {x a y t : S.Curve} {q d : Nat}
    (K : Diamond (R.Points x) (R.Points a) (R.Points y) (R.Points t) q d),
    Genuine K → ∀ U V, Presents K.verify U V →
    ∃ F : R.Product x y, geometric F ∧ F.Chain U V ∧
      2 * F.size < 2 ^ S.params.exponent ∧ R.split x y U V = some F.first
  /-- The comparison of geometric polarized quotients obeys the row degree laws. -/
  polarized : ∀ {x a y t : S.Curve} {q d : Nat}
    (K : Diamond (R.Points x) (R.Points a) (R.Points y) (R.Points t) q d),
    Genuine K → ∀ (F : R.Product x y), geometric F →
    ∀ E : R.Points a × R.Points t ≃+ R.Points F.first × R.Points F.second,
    (∀ z, E (K.verify z) = F.push z) → Nonempty (R.Polarized E)

theorem Backend.splitting (B : R.Backend) : R.Splitting := by
  intro x a y t q d K φ ψ α β odd short sum U V present
  have h : Genuine K := ⟨φ, ψ, α, β, odd, short, sum⟩
  obtain ⟨F, geo, tower, small, result⟩ := B.execute K h U V present
  obtain ⟨E, fac, _⟩ := PairKernel.compare present tower.kernel
    (K.onto sum (B.divide a) (B.divide t)) tower.onto
  obtain ⟨row⟩ := B.polarized K h F geo E fac
  have lt : F.size < d := by
    have pos := exponent_pos odd short
    have power : 2 ^ S.params.exponent = 2 ^ (S.params.exponent - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  rw [result, ordered K F E fac (row.row R (B.divide _)) (B.degree _ α) lt]

end
end SQIsign.Arithmetic
