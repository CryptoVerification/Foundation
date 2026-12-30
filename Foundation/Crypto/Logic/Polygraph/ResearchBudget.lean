module

public import Foundation.Crypto.Logic.Polygraph.GeneralApproximateGameCoherence
public import Foundation.Crypto.Semantics.Asymptotic.Negligible

/-!
# Charging a sequence of local game comparisons

A finite set of parametrized rules may supply several concrete steps.  Each step
must transport an existing comparison, carry its invariant, and justify the
change in a chosen natural-valued resource. The resource has no default physical
interpretation. In particular, the semantic comparison does not imply a cost.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.ResearchBudget

open CryptoLogic.Polygraph.Experiment
open GeneralApproximateGameCoherence
open scoped ENNReal

noncomputable section

structure Point where
  left : Observed
  right : Observed
  p : GameCoherence.Path left right
  q : GameCoherence.Path left right

structure Charge where
  copies : Nat
  error : ℝ≥0∞
  overhead : Nat

/-- Lists are in execution order. -/
def errorAfter : List Charge → ℝ≥0∞ → ℝ≥0∞
  | [], e => e
  | b :: bs, e => errorAfter bs (b.copies * e + b.error)

def costAfter : List Charge → Nat → Nat
  | [], t => t
  | b :: bs, t => costAfter bs (b.copies * t + b.overhead)

/-- Count each local contribution and the initial input once, then propagate
all later copy factors. Zero copies drop previous contributions. -/
def load : List Charge → Nat → Nat
  | [], w => w
  | b :: bs, w => load bs (b.copies * w + 1)

theorem load_append (xs ys : List Charge) (w : Nat) :
    load (xs ++ ys) w = load ys (load xs w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem errorAfter_append (xs ys : List Charge) (e : ℝ≥0∞) :
    errorAfter (xs ++ ys) e = errorAfter ys (errorAfter xs e) := by
  induction xs generalizing e with
  | nil => rfl
  | cons b bs ih => exact ih _

theorem costAfter_append (xs ys : List Charge) (t : Nat) :
    costAfter (xs ++ ys) t = costAfter ys (costAfter xs t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons b bs ih => exact ih _

structure Transfer (valid : Point → Prop) (cost : Point → Nat)
    (x y : Point) (b : Charge) where
  preserve : valid x → valid y
  lift : valid x → ∀ {e}, Cell4 x.p x.q e → Cell4 y.p y.q (b.copies * e + b.error)
  charge : valid x → cost y ≤ b.copies * cost x + b.overhead

abbrev Rules (m : Nat) := Fin m → Point → Point → Charge → Type 1

inductive Trace {m : Nat} (rules : Rules m) : Point → Point → List Charge → Type 1 where
  | nil (x) : Trace rules x x []
  | cons {x y z b bs} (i : Fin m) (step : rules i x y b) (tail : Trace rules y z bs) :
      Trace rules x z (b :: bs)

variable {m : Nat} {rules : Rules m} {valid : Point → Prop} {cost : Point → Nat}
    {x y z : Point} {bs cs : List Charge}

/-- A catalogue is checked once, with a proof for every instance of each rule. -/
abbrev Checked {k : Nat} (rs : Rules k) (guard : Point → Prop) (measure : Point → Nat) :=
  ∀ i a c b, rs i a c b → Transfer guard measure a c b

def Trace.append (p : Trace rules x y bs) (q : Trace rules y z cs) :
    Trace rules x z (bs ++ cs) := by
  induction p with
  | nil => exact q
  | cons i h _ ih => exact .cons i h (ih q)

structure Result (guard : Point → Prop) (measure : Point → Nat)
    (target : Point) (error : ℝ≥0∞) (time : Nat) where
  valid : guard target
  comparison : Cell4 target.p target.q error
  charged : measure target ≤ time

def Trace.run (p : Trace rules x y bs) (ok : Checked rules valid cost)
    {e : ℝ≥0∞} {t : Nat} (start : Result valid cost x e t) :
    Result valid cost y (errorAfter bs e) (costAfter bs t) := by
  induction p generalizing e t with
  | nil => exact start
  | @cons a c d b tail i h _ ih =>
    let step := ok i a c b h
    exact ih ⟨step.preserve start.valid, step.lift start.valid start.comparison,
      (step.charge start.valid).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left b.copies start.charged) b.overhead)⟩

theorem envelope (charges : List Charge) (w t T : Nat) (e E : ℝ≥0∞)
    (h : ∀ b ∈ charges, b.error ≤ E ∧ b.overhead ≤ T)
    (he : e ≤ w * E) (ht : t ≤ w * T) :
    errorAfter charges e ≤ load charges w * E ∧ costAfter charges t ≤ load charges w * T := by
  induction charges generalizing w t e with
  | nil => exact ⟨he, ht⟩
  | cons b tail ih =>
    have first := h b (by simp)
    apply ih _ _ _ (fun c hc => h c (List.mem_cons_of_mem _ hc))
    · calc
        _ ≤ (b.copies : ℝ≥0∞) * (w * E) + E :=
          add_le_add (mul_le_mul_right he _) first.1
        _ = _ := by simp [add_mul, mul_assoc]
    · calc
        _ ≤ b.copies * (w * T) + T :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ht) first.2
        _ = _ := by simp [Nat.add_mul, Nat.mul_assoc]

/-- One local comparison adds its own error when the already compared paths
are followed by two new paths. Only the resource and invariant need separate
proofs for this context. -/
def Transfer.seq {l mid r : Observed} {p q : GameCoherence.Path l mid}
    {u v : GameCoherence.Path mid r} {δ : ℝ≥0∞} {t : Nat}
    (next : Cell4 u v δ)
    (guard : valid ⟨l, mid, p, q⟩ → valid ⟨l, r, .seq p u, .seq q v⟩)
    (price : valid ⟨l, mid, p, q⟩ →
      cost ⟨l, r, .seq p u, .seq q v⟩ ≤ cost ⟨l, mid, p, q⟩ + t) :
    Transfer valid cost ⟨l, mid, p, q⟩ ⟨l, r, .seq p u, .seq q v⟩ ⟨1, δ, t⟩ where
  preserve := guard
  lift _ {_} cell := by simpa using Cell4.seq cell next
  charge h := by simpa using price h

/-- Running a closed path twice is sequential kernel composition, not copying
a sampled output. -/
def Transfer.twice {l : Observed} {p q : GameCoherence.Path l l} {t : Nat}
    (guard : valid ⟨l, l, p, q⟩ → valid ⟨l, l, .seq p p, .seq q q⟩)
    (price : valid ⟨l, l, p, q⟩ →
      cost ⟨l, l, .seq p p, .seq q q⟩ ≤ 2 * cost ⟨l, l, p, q⟩ + t) :
    Transfer valid cost ⟨l, l, p, q⟩ ⟨l, l, .seq p p, .seq q q⟩ ⟨2, 0, t⟩ where
  preserve := guard
  lift _ {_} cell := by simpa [two_mul] using Cell4.seq cell cell
  charge := price

/-- The coarse envelope can be bounded by depth times a product. Clipping
zero factors at one keeps the bound valid after a reset. -/
theorem load_le (charges : List Charge) (w : Nat) :
    load charges w ≤ (w + charges.length) * (charges.map (fun b => max 1 b.copies)).prod := by
  induction charges generalizing w with
  | nil => simp [load]
  | cons b tail ih =>
    simp only [load, List.length_cons, List.map_cons, List.prod_cons]
    refine (ih (b.copies * w + 1)).trans ?_
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hb : 1 ≤ max 1 b.copies := le_max_left _ _
    have hc : b.copies ≤ max 1 b.copies := le_max_right _ _
    rw [Nat.add_mul, Nat.mul_comm b.copies]
    have ht := Nat.mul_le_mul_left w hc
    have hl := Nat.mul_le_mul_left (tail.length + 1) hb
    omega

theorem polynomial_load (charges : Nat → List Charge)
    (depth : PolynomiallyBounded (fun n => (charges n).length))
    (growth : PolynomiallyBounded (fun n =>
      ((charges n).map (fun b => max 1 b.copies)).prod)) :
    PolynomiallyBounded (fun n => load (charges n) 1) :=
  PolynomiallyBounded.mono (fun n => load_le (charges n) 1)
    (((PolynomiallyBounded.const 1).add depth).mul growth)

/-- Uniform local envelopes plus polynomial cumulative load suffice even
when the number of instantiated steps varies with the parameter. -/
theorem asymptotic {src dst : Nat → Point} {charges : Nat → List Charge}
    {seed E : Nat → ℝ≥0∞} {initial T : Nat → Nat}
    (paths : ∀ n, Trace rules (src n) (dst n) (charges n))
    (ok : Checked rules valid cost)
    (start : ∀ n, Result valid cost (src n) (seed n) (initial n))
    (base : ∀ n, seed n ≤ E n ∧ initial n ≤ T n)
    (step : ∀ n, ∀ b ∈ charges n, b.error ≤ E n ∧ b.overhead ≤ T n)
    (small : Negligible E) (cheap : PolynomiallyBounded T)
    (weight : PolynomiallyBounded (fun n => load (charges n) 1)) :
    (∀ n, valid (dst n) ∧ (dst n).p.loss = (dst n).q.loss) ∧
    Negligible (fun n => Foundation.Probability.GeneralKernelVariation.distance
      (dst n).left.program.eval (dst n).p.kernel (dst n).q.kernel) ∧
    PolynomiallyBounded (fun n => cost (dst n)) := by
  let result := fun n => (paths n).run ok (start n)
  have env := fun n => envelope (charges n) 1 (initial n) (T n) (seed n) (E n)
    (step n) (by simpa using (base n).1) (by simpa using (base n).2)
  exact ⟨fun n => ⟨(result n).valid, (result n).comparison.sound.loss_eq⟩,
    Negligible.mono (fun n => (result n).comparison.sound.kernel_bound.trans (env n).1)
      (small.mul_polynomial weight),
    PolynomiallyBounded.mono (fun n => (result n).charged.trans (env n).2)
      (weight.mul cheap)⟩

/-! A checked two-rule example. The resource counts primitive step
occurrences on the second path, regardless of possible term sharing. -/
namespace Example

def steps {l r : Observed} : GameCoherence.Path l r → Nat
  | .identity _ => 0
  | .step _ => 1
  | .seq a b => steps a + steps b

inductive Catalog : Fin 2 → Point → Point → Charge → Type 1 where
  | extend {l mid r : Observed} {p q : GameCoherence.Path l mid}
      {u v : GameCoherence.Path mid r} {δ : ℝ≥0∞} (next : Cell4 u v δ) :
      Catalog 0 ⟨l, mid, p, q⟩ ⟨l, r, .seq p u, .seq q v⟩ ⟨1, δ, steps v⟩
  | repeatLoop {l : Observed} (p q : GameCoherence.Path l l) :
      Catalog 1 ⟨l, l, p, q⟩ ⟨l, l, .seq p p, .seq q q⟩ ⟨2, 0, 0⟩

def checked : Checked Catalog (fun _ => True) (fun a => steps a.q) := by
  intro i a c b rule
  cases rule with
  | extend next => exact Transfer.seq next (fun h => h) (fun _ => le_rfl)
  | repeatLoop p q => exact Transfer.twice (fun h => h) (fun _ => by simp [steps, two_mul])

/-- Extending then repeating charges the new local error twice. -/
theorem extend_then_repeat {l : Observed} {p q u v : GameCoherence.Path l l}
    {e δ : ℝ≥0∞} (seed : Cell4 p q e) (next : Cell4 u v δ) :
    let x := GameCoherence.Path.seq p u
    let y := GameCoherence.Path.seq q v
    steps (.seq y y) ≤ 2 * (steps q + steps v) ∧
    GeneralApproximateGameCoherence.Comparison (.seq x x) (.seq y y) (2 * (e + δ)) := by
  let path := Trace.cons 0 (Catalog.extend (p := p) (q := q) next)
    (.cons 1 (.repeatLoop _ _) (.nil _))
  let result := path.run checked (e := e) (t := steps q) ⟨trivial, seed, le_rfl⟩
  exact ⟨by simpa [costAfter] using result.charged,
    by simpa [errorAfter] using result.comparison.sound⟩

/-- Finite catalogue size does not bound the number of primitive occurrences. -/
def doubled {l : Observed} (q : GameCoherence.Path l l) : Nat → GameCoherence.Path l l
  | 0 => q
  | n + 1 => .seq (doubled q n) (doubled q n)

def doublingTrace {l : Observed} (p q : GameCoherence.Path l l) (n : Nat) :
    Trace Catalog ⟨l, l, p, q⟩ ⟨l, l, doubled p n, doubled q n⟩
      (List.replicate n ⟨2, 0, 0⟩) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ']
    exact ih.append (.cons 1 (.repeatLoop _ _) (.nil _))

theorem steps_doubled {l : Observed} (q : GameCoherence.Path l l) (n : Nat) :
    steps (doubled q n) = 2 ^ n * steps q := by
  induction n with
  | zero => simp [doubled]
  | succ n ih => simp [doubled, steps, ih, pow_succ', Nat.add_mul, two_mul]

end Example

end
end CryptoLogic.Polygraph.ResearchBudget
