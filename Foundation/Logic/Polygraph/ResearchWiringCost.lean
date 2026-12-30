module

public import Foundation.Logic.Polygraph.FiniteWiringCoherence

/-!
# Size of the normalization-relative comparison

Count occurrences of generator and structural law schemata, including all
tuple branches. A schema's boundary, term arguments, sharing and kernel
checking cost are outside this measure.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.FiniteWiring.Higher.Research

/-- Charge a node of the input derivation by its constructor class.
Tuple nodes have arbitrary finite arity, including zero. -/
def weight (unit reverse chain context primitive : Nat) :
    {n m : Nat} → {a b : Circuit n m} → Cell a b → Nat
  | _, _, _, _, .refl _ => unit
  | _, _, _, _, .symm p => weight unit reverse chain context primitive p + reverse
  | _, _, _, _, .trans p q =>
      weight unit reverse chain context primitive p + weight unit reverse chain context primitive q + chain
  | _, _, _, _, .seq p q | _, _, _, _, .tensor p q =>
      weight unit reverse chain context primitive p + weight unit reverse chain context primitive q + context
  | _, _, _, _, .tuple ps =>
      (List.ofFn fun i => weight unit reverse chain context primitive (ps i)).sum + context
  | _, _, _, _, _ => primitive

variable {n m : Nat} {a b : Circuit n m}

def nodes (p : Cell a b) := weight 1 1 1 1 1 p

def localCost (p : Cell a b) := weight 1 3 1 4 1 p

private theorem branches {k : Nat} (g l w : Fin k → Nat)
    (h : ∀ i, g i + l i = w i) :
    (List.ofFn g).sum + (List.ofFn l).sum = (List.ofFn w).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    have ht := ih (fun i => g i.succ) (fun i => l i.succ) (fun i => w i.succ)
      (fun i => h i.succ)
    have hh := h 0
    omega

theorem contract_cost (p : Cell a b) (r : Fin m → Fin n)
    (s : a.routing = r) (t : b.routing = r) :
    (contract p r s t).generatorCount + (contract p r s t).lawCount = localCost p := by
  unfold localCost
  induction p with
  | refl => rfl
  | symm p ih =>
    specialize ih r t s
    simp only [contract, Four.generatorCount, Four.lawCount, Four.assoc, Four.leftInv,
      Four.leftUnit, weight]
    omega
  | trans p q ih jh =>
    specialize ih r s (p.routing_eq.symm.trans s)
    specialize jh r (p.routing_eq.symm.trans s) t
    simp only [contract, Four.generatorCount, Four.lawCount, Four.assoc, weight]
    omega
  | seq p q ih jh | tensor p q ih jh =>
    cases s
    specialize ih _ rfl p.routing_eq.symm
    specialize jh _ rfl q.routing_eq.symm
    simp only [contract, seqContract, tensorContract, Four.generatorCount, Four.lawCount,
      Four.assoc, weight]
    omega
  | tuple ps ih =>
    cases s
    have ht := branches _ _ _ (fun i => ih i _ rfl (ps i).routing_eq.symm)
    simp only [contract, tupleContract, Four.generatorCount, Four.lawCount, Four.assoc, weight]
    omega
  | _ => rfl

theorem coherent_cost (p q : Cell a b) :
    (coherent p q).generatorCount + (coherent p q).lawCount = localCost p + localCost q + 6 := by
  have hp := contract_cost p _ rfl p.routing_eq.symm
  have hq := contract_cost q _ rfl p.routing_eq.symm
  simp only [coherent, factor, Four.generatorCount, Four.lawCount, Four.rightUnit, Four.rightInv,
    Four.assoc]
  omega

private theorem branch_bound {k : Nat} (w n : Fin k → Nat)
    (h : ∀ i, w i ≤ 4 * n i) :
    (List.ofFn w).sum ≤ 4 * (List.ofFn n).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    have ht := ih (fun i => w i.succ) (fun i => n i.succ) (fun i => h i.succ)
    have hh := h 0
    omega

theorem localCost_le (p : Cell a b) : localCost p ≤ 4 * nodes p := by
  unfold nodes localCost
  induction p with
  | tuple ps ih =>
    have ht := branch_bound _ _ ih
    simp only [weight]
    omega
  | _ => simp only [weight]; omega

theorem coherent_linear (p q : Cell a b) :
    (coherent p q).generatorCount + (coherent p q).lawCount ≤
      4 * (nodes p + nodes q) + 6 := by
  rw [coherent_cost]
  have := localCost_le p
  have := localCost_le q
  omega

/-- Unary tuple congruences add no primitive steps. -/
def nested : Nat → Circuit 1 1
  | 0 => .identity 1
  | d + 1 => .tuple fun _ => nested d

def idle : (d : Nat) → Cell (nested d) (nested d)
  | 0 => .refl _
  | d + 1 => .tuple fun _ => idle d

theorem idle_profile (d : Nat) :
    (idle d).steps = 0 ∧ nodes (idle d) = d + 1 ∧ localCost (idle d) = 4 * d + 1 := by
  unfold nodes localCost
  induction d with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ d ih =>
    simp only [idle, Cell.steps, weight, List.ofFn_succ, List.ofFn_zero, List.sum_cons,
      List.sum_nil]
    omega

/-- Even with a fixed one-wire interface and zero primitive steps,
the chosen comparison algorithm emits unboundedly many schema instances.
This is a statement about this algorithm, not the smallest possible proof. -/
theorem no_step_bound (bound : Nat → Nat → Nat) :
    ∃ (c : Circuit 1 1) (p q : Cell c c),
      p.steps = 0 ∧ q.steps = 0 ∧
      bound p.steps q.steps < (coherent p q).generatorCount + (coherent p q).lawCount := by
  let d := bound 0 0
  obtain ⟨hz, _, hc⟩ := idle_profile d
  refine ⟨nested d, idle d, .refl _, hz, rfl, ?_⟩
  rw [coherent_cost, hc, hz]
  change d < 4 * d + 1 + 1 + 6
  omega

section Interchange
variable {k l : Nat} {x y : Circuit k l}

/-- The two orders of rewriting independent tensor components. -/
def leftFirst (p : Cell a b) (q : Cell x y) : Cell (.tensor a x) (.tensor b y) :=
  .trans (.tensor p (.refl x)) (.tensor (.refl b) q)

def rightFirst (p : Cell a b) (q : Cell x y) : Cell (.tensor a x) (.tensor b y) :=
  .trans (.tensor (.refl a) q) (.tensor p (.refl y))

def charge {p q : Cell a b} (h : Four p q) : Nat := h.generatorCount + h.lawCount

/-- Same indexed problem, two constructive witnesses. Normalization traverses
both input derivations twice. Interchange only uses six structural laws. -/
theorem interchange_profile (p : Cell a b) (q : Cell x y) :
    charge (coherent (leftFirst p q) (rightFirst p q)) =
      2 * (localCost p + localCost q) + 28 ∧
    charge (tensorInterchange p q) = 6 := by
  refine ⟨?_, rfl⟩
  unfold charge
  rw [coherent_cost]
  simp only [localCost, leftFirst, rightFirst, weight]
  omega

/-- No uniform additive bound on the excess number of schematic occurrences
for canonical normalization relative to direct interchange. -/
theorem interchange_gap (limit : Nat) :
    ∃ (c : Circuit 1 1) (p : Cell c c),
      charge (tensorInterchange p p) + limit <
        charge (coherent (leftFirst p p) (rightFirst p p)) := by
  refine ⟨nested limit, idle limit, ?_⟩
  obtain ⟨h, j⟩ := interchange_profile (idle limit) (idle limit)
  rw [h, j, (idle_profile limit).2.2]
  omega

end Interchange

/-- A nonnegative additive path cost cannot descend to the quotient by
higher comparison unless it is trivial. Only two structural laws are needed. -/
theorem invariant_additive_zero
    (cost : ∀ {i j : Nat} {x y : Circuit i j}, Cell x y → Nat)
    (add : ∀ {i j : Nat} {x y z : Circuit i j} (p : Cell x y) (q : Cell y z),
      cost (.trans p q) = cost p + cost q)
    (invariant : ∀ {i j : Nat} {x y : Circuit i j} {p q : Cell x y}, Four p q → cost p = cost q)
    (p : Cell a b) : cost p = 0 := by
  have h := invariant (Four.leftUnit p)
  have k := invariant (Four.rightInv p)
  rw [add] at h k
  omega

end Foundation.Logic.Polygraph.FiniteWiring.Higher.Research
