module

public import Foundation.Crypto.Contextual
public import Foundation.Symmetric.PRFCounter.Logic

/-!
# An independent Boolean context for a game hop

The product rule for two independent Boolean draws and a finite
countermodel to inferring a joint law from its two marginals.
-/

@[expose] public section

namespace Foundation.Examples.ContextualGameHop

open Foundation.Probability Crypto CryptoOracle
open scoped ENNReal
noncomputable section

def flip (b : Bool) : Bool ≃ Bool where
  toFun k := Bool.xor k b
  invFun k := Bool.xor k b
  left_inv k := by cases b <;> cases k <;> rfl
  right_inv k := by cases b <;> cases k <;> rfl

def fresh (b : Bool) : PMF (Bool × Bool) :=
  (Coupling.independent sampleBit sampleBit).joint.map (Prod.map (flip b) id)

def shared (b : Bool) : PMF (Bool × Bool) :=
  sampleBit.map fun k => (flip b k, k)

def agrees (pair : Bool × Bool) : Prop := pair.1 = pair.2

theorem marginal (b : Bool) : (shared b).map Prod.fst = sampleBit ∧
    (shared b).map Prod.snd = sampleBit := by
  simp only [shared, PMF.map_comp, Function.comp_def]
  exact ⟨uniform_map_equiv (flip b), PMF.map_id _⟩

theorem fresh_eq : fresh false = fresh true := by
  have h : ContextualEquivalence sampleBit sampleBit (flip false) (flip true) :=
    ContextualEquivalence.iff_map.mpr
      ((uniform_map_equiv (flip false)).trans (uniform_map_equiv (flip true)).symm)
  exact ContextualEquivalence.iff_map.mp (h.independent sampleBit)

theorem product_gap :
    probabilityGap (eventProb (fresh false) agrees) (eventProb (fresh true) agrees) = 0 := by
  simp [fresh_eq, probabilityGap]

theorem shared_gap :
    probabilityGap (eventProb (shared false) agrees) (eventProb (shared true) agrees) = 1 := by
  have a : eventProb (shared false) agrees = 1 := by
    rw [shared, eventProb_map, eventProb, PMF.toOuterMeasure_apply_eq_one_iff]
    intro x _
    cases x <;> rfl
  have b : eventProb (shared true) agrees = 0 := by
    rw [shared, eventProb_map, eventProb, PMF.toOuterMeasure_apply_eq_zero_iff]
    exact Set.disjoint_left.mpr fun x _ h => by cases x <;> cases h
  simp [a, b, probabilityGap]

theorem cannot_retain :
    ContextualEquivalence (shared false) (shared true) Prod.fst Prod.fst ∧
    ContextualEquivalence (shared false) (shared true) Prod.snd Prod.snd ∧
    ¬ ContextualEquivalence (shared false) (shared true) id id := by
  refine ⟨ContextualEquivalence.iff_map.mpr ((marginal false).1.trans (marginal true).1.symm),
    ContextualEquivalence.iff_map.mpr ((marginal false).2.trans (marginal true).2.symm), ?_⟩
  intro h
  have e : shared false = shared true := by
    simpa only [PMF.map_id] using ContextualEquivalence.iff_map.mp h
  have gap := shared_gap
  simp [e, probabilityGap] at gap

theorem time_matters :
    ContextualEquivalence (PMF.pure ((), (1 : Nat))) (PMF.pure ((), (2 : Nat)))
      Prod.fst Prod.fst ∧
    ¬ ContextualEquivalence (PMF.pure ((), (1 : Nat))) (PMF.pure ((), (2 : Nat)))
      id id := by
  constructor
  · exact ContextualEquivalence.iff_map.mpr (by simp [PMF.pure_map])
  · intro h
    have e := ContextualEquivalence.iff_map.mp h
    simp only [PMF.map_id] at e
    have hMem : ((), (1 : Nat)) ∈ (PMF.pure ((), (2 : Nat))).support := by
      rw [← e]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    simp at hMem

open Foundation.Symmetric.PRFCounter

/-- A complete adaptive counter computation is replaceable under all
continuations of its returned value, transcript and final counter. -/
theorem adaptive {B V : Type} (capacity length counter : Nat) (side : Bool)
    (p : Program (Request length) (Response length) B)
    (k : Outcome (Request length) (Response length) B Nat → PMF V) :
    ((uniform (Adaptive.Table capacity length)).bind fun t =>
       p.run (oracle t side) counter).bind k =
      (p.run (freshOracle capacity length) counter).bind k := by
  have eq := Adaptive.full_law capacity side counter p
  have step := ContextualRule.under
    (ContextualEquivalence.iff_map.mpr (show PMF.map id _ = PMF.map id _ from
      congrArg (PMF.map id) eq)) (fun b => .sample (k b))
  simpa only [CryptoLogic.Polygraph.Experiment.Program.eval, PMF.map_id] using step.sound

/-- The computational step emits the same two programs, with witnesses
derived independently for each side from source execution alone. -/
theorem compiled (S : Scheme) (time q : Nat → Nat) (code : Interactive.Code)
    (W : Resource.SourceExecution S time q code) :
    ∀ side, Resource.TargetExecution S (Resource.reductionTime S time) q
      (CounterMasking.compile side code) :=
  fun side => Resource.compiled_execution S time q side code W

end
end Foundation.Examples.ContextualGameHop
