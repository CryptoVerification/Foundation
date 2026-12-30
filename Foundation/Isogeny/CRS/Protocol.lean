module

public import Foundation.Isogeny.CRS.Walk

/-!
# CRS protocol over an ordinary isogeny graph

An arithmetic implementation supplies a directed step only for each direction
actually used. All walks start from the model selected by the ordinary trace.
-/

@[expose] public section

namespace CRS

open scoped Classical
noncomputable section

variable {P : Parameters} {V : Graph P}

/-- The two concrete single-step interfaces of the mixed walk. -/
structure Engine (V : Graph P) [MulAction P.Group V.Vertex] where
  /-- Simple transitivity on the graph of the chosen endomorphism ring. -/
  regular : Function.Bijective (CSIDH.orbit P.Group V.base)
  /-- Compute one step with the selected eigenvalue from a curve model. -/
  step : Method → ℕ → ℤ → WeierstrassCurve (ZMod P.p) → V.Vertex
  /-- Positive steps represent the first prime ideal. -/
  positive : ∀ (i : V.Index) x, step (V.rows.get i).method (V.pair i).l (V.pair i).a
    (V.model x) = (V.pair i).forward • x
  /-- A reverse step is needed only for a symmetric coordinate. -/
  negative : ∀ (i : V.Index), (V.rows.get i).method ≠ .ve → ∀ x,
    step (V.rows.get i).method (V.pair i).l (V.pair i).b (V.model x) = (V.pair i).reverse • x

namespace Engine

variable [MulAction P.Group V.Vertex] (E : Engine V)

/-- Transport finiteness from the public field to the class group. -/
@[instance_reducible] def finite : Fintype P.Group :=
  Fintype.ofEquiv V.Vertex (Equiv.ofBijective _ E.regular).symm

/-- Select an eigenvalue once per coordinate, then evaluate the walk. -/
def move (s : V.Secret) (i : V.Index) (x : V.Vertex) :=
  let r := V.rows.get i
  let z := r.exponent (s i)
  let eigen := if z < 0 then (V.pair i).b else (V.pair i).a
  (fun y => E.step r.method r.l eigen (V.model y))^[z.natAbs] x

theorem move_eq (s : V.Secret) (i : V.Index) (x : V.Vertex) :
    E.move s i x = (V.pair i).forward ^ (V.rows.get i).exponent (s i) • x := by
  let r := V.rows.get i
  let f (e : ℤ) := fun y => E.step r.method r.l e (V.model y)
  have pos : f (V.pair i).a = ((V.pair i).forward • ·) := funext (E.positive i)
  have neg (h : r.method ≠ .ve) : f (V.pair i).b = ((V.pair i).forward⁻¹ • ·) := by
    rw [← Split.inverse]
    exact funext (E.negative i h)
  change (f (if r.exponent (s i) < 0 then (V.pair i).b else (V.pair i).a))^[
    (r.exponent (s i)).natAbs] x = (V.pair i).forward ^ r.exponent (s i) • x
  cases he : r.exponent (s i) with
  | ofNat k =>
    rw [if_neg (show ¬ Int.ofNat k < 0 from not_lt.mpr (Int.natCast_nonneg k)), pos, smul_iterate]
    simp
  | negSucc k =>
    have h : r.method ≠ .ve := by
      intro e
      have := r.one_way e (s i)
      omega
    simp [neg h, smul_iterate, zpow_negSucc, inv_pow, pow_succ, mul_smul]
    rw [← mul_smul, mul_comm, mul_smul]

/-- Execute each coordinate in the order of the public table. -/
def walk (s : V.Secret) (x : V.Vertex) :=
  (List.finRange V.rows.length).foldl (fun y i => E.move s i y) x

theorem walk_eq (s : V.Secret) (x : V.Vertex) : E.walk s x = V.classOf s • x := by
  unfold walk Graph.classOf
  generalize List.finRange V.rows.length = l
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, move_eq, ← mul_smul, mul_comm, List.map_cons, List.prod_cons]

/-- Serialize the final curve of the key-generation walk. -/
def key (s : V.Secret) := (V.model (E.walk s V.base)).j

/-- Reconstruct, check the ordinary graph and act on the peer's vertex. -/
def derive (s : V.Secret) (j : ZMod P.p) : Option (ZMod P.p) :=
  if h : V.member j then some (V.model (E.walk s ⟨j, h⟩)).j else none

theorem rejected (s : V.Secret) (j : ZMod P.p) : E.derive s j = none ↔ ¬V.member j := by
  by_cases h : V.member j <;> simp [derive, h]

theorem key_eq (s : V.Secret) : E.key s = (V.classOf s • V.base).val := by
  rw [key, Graph.recover, walk_eq]

theorem shared (s t : V.Secret) :
    E.derive s (E.key t) = some ((V.classOf s * V.classOf t) • V.base).val := by
  rw [key_eq, derive, dif_pos (V.classOf t • V.base).property, Graph.recover, walk_eq, mul_smul]

theorem correct (s t : V.Secret) :
    ∃ j, E.derive s (E.key t) = some j ∧ E.derive t (E.key s) = some j := by
  rw [shared, shared, mul_comm (V.classOf t)]
  exact ⟨_, rfl, rfl⟩

end Engine
end
end CRS
