module

public import Foundation.FiatShamir.ROM

/-!
# Splitting the classical random oracle at an injective address encoding

A typed oracle handles the range of the encoding. A separate persistent
table answers every other input. The proof is pointwise in the initial
tables and does not require a finite address space.
-/

@[expose] public section

namespace SQIsign.Wire

open CryptoOracle.RandomOracle FiatShamir Foundation.Probability
noncomputable section

/-- A recognizable section of an unrestricted random-oracle address space. -/
structure Partition (D B : Type) where
  /-- Injection of typed requests. -/
  put : D → B
  /-- Partial inverse. -/
  get : B → Option D
  /-- The decoder recognizes exactly the range. -/
  exact_range : ∀ b i, get b = some i ↔ put i = b

namespace Partition

variable {D B C X Y : Type} [DecidableEq D] [DecidableEq B] (P : Partition D B)

/-- The unrestricted table splits into the typed oracle and the private
cache for addresses outside the image of the injection. -/
structure Agrees (r : Table B C) (t : Table D C) (u : Table B C) : Prop where
  /-- Previously answered typed requests. -/
  inside : ∀ i, r.lookup (P.put i) = t.lookup i
  /-- Previously answered requests outside the typed section. -/
  outside : ∀ b, P.get b = none → r.lookup b = u.lookup b

theorem empty : P.Agrees (C := C) [] [] [] := ⟨fun _ => rfl, fun _ _ => rfl⟩

variable {P} {r u : Table B C} {t : Table D C}

omit [DecidableEq D] [DecidableEq B] in
private theorem disjoint (i : D) (b : B) (h : P.get b = none) : P.put i ≠ b :=
  fun e => by rw [(P.exact_range _ _).mpr e] at h; contradiction

theorem Agrees.put (a : P.Agrees r t u) (i : D) (c : C) :
    P.Agrees ((P.put i, c) :: r) ((i, c) :: t) u := by
  constructor
  · intro j
    by_cases e : j = i
    · subst j; simp
    have ne : P.put j ≠ P.put i := fun h => e (Option.some.inj
      (((P.exact_range _ _).mpr h).symm.trans ((P.exact_range _ _).mpr rfl)))
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr ne, a.inside]
  · intro b hb
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (disjoint i b hb).symm, a.outside b hb]

theorem Agrees.other (a : P.Agrees r t u) (b : B) (h : P.get b = none) (c : C) :
    P.Agrees ((b, c) :: r) t ((b, c) :: u) := by
  constructor
  · intro i
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (disjoint i b h), a.inside]
  · intro b' h'
    simp [List.lookup_cons, a.outside b' h']

variable [Fintype C] [Nonempty C]

theorem Agrees.step (a : P.Agrees r t u) (i : D)
    (f : Table B C × C → PMF X) (g : Table D C × C → PMF X)
    (h : ∀ r' t' c, P.Agrees r' t' u → f (r', c) = g (t', c)) :
    (oracle r (P.put i)).bind f = (oracle t i).bind g := by
  cases e : t.lookup i with
  | some c =>
    rw [known _ _ _ ((a.inside i).trans e), known _ _ _ e, PMF.pure_bind, PMF.pure_bind]
    exact h _ _ _ a
  | none =>
    rw [fresh _ _ ((a.inside i).trans e), fresh _ _ e, PMF.bind_map, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun c => h _ _ c (a.put i c))

theorem Agrees.step_other (a : P.Agrees r t u) (b : B) (hb : P.get b = none)
    (f g : Table B C × C → PMF X)
    (h : ∀ r' u' c, P.Agrees r' t u' → f (r', c) = g (u', c)) :
    (oracle r b).bind f = (oracle u b).bind g := by
  cases e : u.lookup b with
  | some c =>
    rw [known _ _ _ ((a.outside b hb).trans e), known _ _ _ e, PMF.pure_bind, PMF.pure_bind]
    exact h _ _ _ a
  | none =>
    rw [fresh _ _ ((a.outside b hb).trans e), fresh _ _ e, PMF.bind_map, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun c => h _ _ c (a.other b hb c))

/-- Expose encoded addresses in an honest query tree. -/
def expose (P : Partition D B) (p : Query D C X) : Query B C X :=
  p.handle fun i => .ask (P.put i) .done

/-- Every honest subroutine and its continuation use the same global cache. -/
theorem Agrees.expose_bind (a : P.Agrees r t u) (p : Query D C X)
    (f : X → Query B C Y) (g : X → Query D C Y)
    (h : ∀ r' t' x, P.Agrees r' t' u → ROM.run (f x) r' = ROM.run (g x) t') :
    ROM.run ((P.expose p).bind f) r = ROM.run (p.bind g) t := by
  unfold expose
  induction p generalizing r t with
  | done x => exact h _ _ _ a
  | draw μ k ih =>
    simp only [Query.handle, Query.bind, ROM.run]
    exact congrArg (PMF.bind μ) (funext fun y => ih y a)
  | ask i k ih =>
    simp only [Query.handle, Query.bind, ROM.run]
    exact a.step i _ _ fun _ _ c e => ih c e

theorem Agrees.expose_run (a : P.Agrees r t u) (p : Query D C X) :
    ROM.run (P.expose p) r = ROM.run p t := by
  have e := a.expose_bind p Query.done Query.done (fun _ _ _ _ => rfl)
  change ROM.run (P.expose p >>= pure) r = ROM.run (p >>= pure) t at e
  simpa using e

end Partition
end
end SQIsign.Wire
