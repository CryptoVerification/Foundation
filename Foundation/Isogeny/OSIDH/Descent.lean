module

public import Foundation.Isogeny.OSIDH.Protocol

/-!
# Construction of the private descending ladders

A shallow prefix where directions have been separated is tabulated. Below it,
one linear polynomial gcd supplies each new entry. The table is public and
independent of the two private vectors.
-/

@[expose] public section

namespace OSIDH

open scoped Classical
noncomputable section

variable {K S : Type} [Field K] {d r : ℕ}

/-- Coherent rows of a vertical ladder below a precomputed head. -/
inductive Ladder (L Q : K → Polynomial K) : K → List K → List K → Prop
  /-- No more vertical edges remain. -/
  | done (y : K) : Ladder L Q y [] []
  /-- One regular square followed by the rest of the ladder. -/
  | step {y z w : K} {zs ws : List K}
      (vertical : (L y).IsRoot w) (horizontal : (Q z).IsRoot w)
      (degree : (EuclideanDomain.gcd (L y) (Q z)).natDegree = 1)
      (tail : Ladder L Q w zs ws) : Ladder L Q y (z :: zs) (w :: ws)

/-- Complete the descending ladder with the new seed at the head. -/
def descend (L Q : K → Polynomial K) : K → List K → Option (List K)
  | _, [] => some []
  | y, z :: zs => do
    let w ← corner (L y) (Q z)
    let ws ← descend L Q w zs
    return w :: ws

theorem Ladder.complete {L Q : K → Polynomial K} {y : K} {zs ws : List K}
    (h : Ladder L Q y zs ws) : descend L Q y zs = some ws := by
  induction h with
  | done => rfl
  | step vertical horizontal degree _ ih =>
    have h := corner_iff.mpr ⟨degree, vertical, horizontal⟩
    simp [descend, h, ih]

/-- A shallow orientation label and the deeper descending invariants. -/
abbrev Chain (S K : Type) := S × List K

/-- A precomputed transition table on labels, with the remaining modular equations. -/
structure Table (S K : Type) [Field K] (d : ℕ) where
  /-- Invariant of the last precomputed level. -/
  head : S → K
  /-- Transition on shallow labels, with the selected sign. -/
  jump : Fin d → Bool → S → S
  /-- Specialized modular polynomial for the descending degree. -/
  vertical : K → Polynomial K
  /-- Specialized modular polynomials for the horizontal degrees. -/
  horizontal : Equations d K

namespace Table

variable (T : Table S K d)

/-- Read only the terminal invariant. -/
def tip (w : Chain S K) := w.2.getLastD (T.head w.1)

/-- One horizontal action on the chain via descending ladder completion. -/
def step (i : Fin d) (b : Bool) (w : Chain S K) : Option (Chain S K) :=
  let h := T.jump i b w.1
  (descend T.vertical (T.horizontal i) (T.head h) w.2).map (Prod.mk h)

/-- Compute a prescribed number of horizontal steps, keeping all endpoints. -/
def repeatSteps (i : Fin d) (b : Bool) : ℕ → Chain S K → Option (Chain S K × List K)
  | 0, w => some (w, [])
  | k + 1, w => do
    let u ← T.step i b w
    let ys ← repeatSteps i b k u
    return (ys.1, T.tip u :: ys.2)

/-- Iterate signed coordinates over the descending chains. -/
def walk (s : CSIDH.Secret d r) : List (Fin d) → Chain S K → Option (Chain S K)
  | [], w => some w
  | i :: is, w =>
    let z := CSIDH.exponent s i
    (T.repeatSteps i (decide (z < 0)) z.natAbs w).bind fun t => walk s is t.1

/-- Gather rows only after all of them have succeeded. -/
def collect (r : ℕ) (w : Chain S K) : Option (Public d K) :=
  if h : ∀ i b, (T.repeatSteps i b r w).isSome then
    some ⟨T.tip w, fun i b => ((T.repeatSteps i b r w).get (h i b)).2⟩
  else none

/-- Key generation from the public chain and secret vector alone. -/
def keygen (w : Chain S K) (s : CSIDH.Secret d r) : Option (Public d K) :=
  (T.walk s (List.finRange d) w).bind (T.collect r)

end Table

variable {G E : Type} [CommGroup G] [MulAction G E]

/-- The geometric relation between an oriented curve and its descending chain. -/
structure Descent (A : Graph G E K d) (T : Table S K d) (n : ℕ) where
  /-- The chain representation. -/
  chain : E → Chain S K
  /-- Number of levels below the tabulated prefix. -/
  depth : ∀ x, (chain x).2.length = n
  /-- Endpoint consistency. -/
  tip : ∀ x, T.tip (chain x) = A.j x
  /-- Table transition on the precomputed prefix. -/
  jump : ∀ i b x, T.jump i b (chain x).1 = (chain (A.stride i b • x)).1
  /-- Both phases use the same horizontal equations. -/
  same : T.horizontal = A.equations
  /-- Local equations and gcd degrees for the private ladders. -/
  cells : ∀ i b x, Ladder T.vertical (T.horizontal i)
    (T.head (chain (A.stride i b • x)).1) (chain x).2 (chain (A.stride i b • x)).2

namespace Descent

variable {A : Graph G E K d} {T : Table S K d} {n : ℕ} (D : Descent A T n)

theorem step (i : Fin d) (b : Bool) (x : E) :
    T.step i b (D.chain x) = some (D.chain (A.stride i b • x)) := by
  simp [Table.step, D.jump, (D.cells i b x).complete]

theorem repeated (i : Fin d) (b : Bool) (k : ℕ) (x : E) :
    T.repeatSteps i b k (D.chain x) =
      some (D.chain (A.stride i b ^ k • x), A.row i b k x) := by
  induction k generalizing x with
  | zero => simp [Table.repeatSteps, Graph.row]
  | succ k ih =>
    simp [Table.repeatSteps, Graph.row, D.step, ih, D.tip, pow_succ, mul_smul]

theorem walk (s : CSIDH.Secret d r) (idx : List (Fin d)) (x : E) :
    T.walk s idx (D.chain x) = some (D.chain
      (((idx.map fun i => A.prime i ^ CSIDH.exponent s i).prod) • x)) := by
  induction idx generalizing x with
  | nil => simp [Table.walk]
  | cons i idx ih =>
    simp only [Table.walk, D.repeated, Option.bind_some, ih, List.map_cons, List.prod_cons,
      A.signed]
    rw [← mul_smul, mul_comm]

theorem collect (r : ℕ) (x : E) : T.collect r (D.chain x) = some (A.publish r x) := by
  unfold Table.collect
  split
  next h =>
    apply congrArg some
    unfold Graph.publish
    rw [D.tip]
    congr 1
    funext i b
    have e := D.repeated i b r x
    exact congrArg Prod.snd (Option.some.inj ((Option.some_get (h i b)).trans e))
  next h => exact (h (by intro i b; simp [D.repeated])).elim

theorem keygen (s : CSIDH.Secret d r) :
    T.keygen (D.chain A.base) s = some (A.key s) := by
  rw [Table.keygen, D.walk, Option.bind_some, D.collect]
  rfl

/-- Agreement of both complete programs, starting from a public descending chain. -/
theorem agreement (s t : CSIDH.Secret d r) :
    ∃ j, (T.keygen (D.chain A.base) t).bind (derive T.horizontal s) = some j ∧
      (T.keygen (D.chain A.base) s).bind (derive T.horizontal t) = some j := by
  rw [D.keygen, D.keygen, Option.bind_some, Option.bind_some, D.same]
  exact A.correct s t

end Descent
end
end OSIDH
