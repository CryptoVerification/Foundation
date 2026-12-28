module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Discrete probability kernels

Discrete stochastic maps. The operations are universe-polymorphic so that a large state space
can feed a small Boolean observer. The fixed-universe category and its Markov structure are
bundled separately.
-/

@[expose] public section

namespace Foundation.Probability

open scoped ENNReal

/-- A discrete stochastic map. No finiteness of the carrier is required. -/
abbrev Kernel (X Y : Type*) := X → PMF Y

namespace Kernel

noncomputable section

variable {W X Y Z : Type*}

/-- A function interpreted without any fresh random choice. -/
def det (f : X → Y) : Kernel X Y := fun x => PMF.pure (f x)

/-- Kleisli composition, in diagrammatic order. -/
def seq (f : Kernel X Y) (g : Kernel Y Z) : Kernel X Z := fun x => (f x).bind g

/-- Composition only observes the second kernel on states reachable from the first. -/
theorem seq_congr_of_support (p : Kernel X Y) (f g : Kernel Y Z)
    (h : ∀ x y, y ∈ (p x).support → f y = g y) : seq p f = seq p g := by
  funext x
  unfold seq
  rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
  congr 1
  funext y hy
  exact h x y hy

theorem id_seq (f : Kernel X Y) : seq (det id) f = f :=
  funext fun x => PMF.pure_bind x f

theorem seq_id (f : Kernel X Y) : seq f (det id) = f :=
  funext fun x => (f x).bind_pure

theorem seq_assoc (f : Kernel W X) (g : Kernel X Y) (h : Kernel Y Z) :
    seq (seq f g) h = seq f (seq g h) :=
  funext fun w => PMF.bind_bind (f w) g h

theorem det_seq (f : X → Y) (g : Kernel Y Z) : seq (det f) g = g ∘ f :=
  funext fun x => PMF.pure_bind (f x) g

theorem seq_det (f : Kernel X Y) (g : Y → Z) :
    seq f (det g) = fun x => (f x).map g := rfl

/-- A single draw is a map from the unit. -/
def state (p : PMF X) : Kernel Unit X := fun _ => p

theorem state_seq (p : PMF X) (f : Kernel X Y) :
    seq (state p) f = state (p.bind f) := rfl

/-- Retain the sampled input together with the output of its conditional kernel. -/
def joint (p : PMF X) (f : Kernel X Y) : PMF (X × Y) :=
  p.bind fun x => (f x).map (Prod.mk x)

theorem joint_apply (p : PMF X) (f : Kernel X Y) (x : X) (y : Y) :
    joint p f (x, y) = p x * f x y := by
  classical
  unfold joint
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro other different
      simp [Ne.symm different]
  · intro other different
    have zero : ((f other).map (Prod.mk other)) (x, y) = 0 := by
      rw [PMF.map_apply]
      apply ENNReal.tsum_eq_zero.mpr
      intro b
      simp [Ne.symm different]
    rw [zero, mul_zero]

/-- The joint law determines the conditional law exactly on the support of the input. -/
theorem joint_eq_iff (p : PMF X) (f g : Kernel X Y) :
    joint p f = joint p g ↔ ∀ x ∈ p.support, f x = g x := by
  constructor
  · intro same x hx
    apply PMF.ext
    intro y
    apply (ENNReal.mul_right_inj ((PMF.mem_support_iff p x).mp hx) (p.apply_ne_top x)).mp
    rw [← joint_apply, ← joint_apply, same]
  · intro same
    apply PMF.ext
    rintro ⟨x, y⟩
    rw [joint_apply, joint_apply]
    by_cases hx : p x = 0
    · simp [hx]
    · rw [same x ((PMF.mem_support_iff p x).mpr hx)]

/-- Independent random choices, conditional on the two inputs. -/
def tensor (f : Kernel W X) (g : Kernel Y Z) : Kernel (W × Y) (X × Z) :=
  fun p => (f p.1).bind fun x => (g p.2).map (Prod.mk x)

theorem tensor_det (f : W → X) (g : Y → Z) :
    tensor (det f) (det g) = det (Prod.map f g) := by
  funext p
  simp only [tensor, det, PMF.pure_bind, PMF.pure_map, Prod.map]

/-- Independent components can be composed separately. The exchange step
uses commutativity of the distribution monad, not just associativity. -/
theorem tensor_seq {U V : Type*} (f : Kernel W X) (g : Kernel Y Z)
    (h : Kernel X U) (k : Kernel Z V) :
    seq (tensor f g) (tensor h k) = tensor (seq f h) (seq g k) := by
  funext p
  simp only [seq, tensor, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.map_bind]
  exact congrArg (f p.1).bind (funext fun x =>
    PMF.bind_comm (g p.2) (h x) (fun z u => (k z).map (Prod.mk u)))

/-- Iteration of one endomorphism, with zero iterations the identity. -/
def power (f : Kernel X X) : Nat → Kernel X X
  | 0 => det id
  | n + 1 => seq f (power f n)

theorem power_add (f : Kernel X X) (m n : Nat) :
    power f (m + n) = seq (power f m) (power f n) := by
  induction m with
  | zero => rw [Nat.zero_add, power, id_seq]
  | succ m ih => rw [Nat.succ_add, power, ih, power, seq_assoc]

/-- Pull an ordinary event back along a stochastic map. -/
abbrev test (f : Kernel X Y) (P : Y → Prop) (x : X) : ℝ≥0∞ :=
  (f x).toOuterMeasure {y | P y}

/-- A quantitative postcondition is pulled back by taking its expectation. -/
def wp (f : Kernel X Y) (q : Y → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∑' y, f x y * q y

theorem wp_mono (f : Kernel X Y) : Monotone (wp f) :=
  fun _ _ h x => ENNReal.tsum_le_tsum fun y => mul_le_mul_right (h y) (f x y)

theorem wp_det (f : X → Y) (q : Y → ℝ≥0∞) : wp (det f) q = q ∘ f := by
  classical
  funext x
  simp [wp, det, PMF.pure_apply, ite_mul]

theorem wp_seq (f : Kernel X Y) (g : Kernel Y Z) (q : Z → ℝ≥0∞) :
    wp (seq f g) q = wp f (wp g q) := by
  funext x
  simp only [wp, seq, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    mul_assoc]
  exact ENNReal.tsum_comm

theorem wp_one (f : Kernel X Y) : wp f (fun _ => 1) = fun _ => 1 := by
  funext x
  simpa only [wp, mul_one] using (f x).tsum_coe

theorem test_eq_wp (f : Kernel X Y) (P : Y → Prop) :
    test f P = wp f ({y | P y}.indicator fun _ => 1) := by
  classical
  funext x
  simp only [test, PMF.toOuterMeasure_apply, wp, Set.indicator_apply, Set.mem_ofPred_eq, mul_ite,
    mul_one, mul_zero]

theorem test_seq (f : Kernel X Y) (g : Kernel Y Z) (P : Z → Prop) :
    test (seq f g) P = wp f (test g P) := by
  rw [test_eq_wp, test_eq_wp g, wp_seq]

theorem test_det (f : Kernel X Y) (g : Y → Z) (P : Z → Prop) :
    test (seq f (det g)) P = test f (P ∘ g) := by
  funext x
  exact PMF.toOuterMeasure_map_apply _ _ _

end
end Kernel
end Foundation.Probability
