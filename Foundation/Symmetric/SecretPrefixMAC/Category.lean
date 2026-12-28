module

public import Foundation.Crypto.Semantics.Security.Category
public import Foundation.Crypto.Semantics.TimedBudgetCategory
public import Foundation.Symmetric.SecretPrefixMAC.EndToEnd

/-!
# Categorical observations of a secret-prefix MAC execution

Categorical observations of one complete, linked execution. The
quantitative predicate forgets time, while arbitrary postprocessing on
the budgeted arrow retains the exact joint law with the clock.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole.Semantics

open CategoryTheory CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Probability CryptoLogic
open scoped ENNReal
set_option maxHeartbeats 800000

variable {s : Settings} (p : Profile s)

noncomputable def publicProblem : Problem := ⟨source s, (sourceRuntime p).adversaries⟩
noncomputable def idealProblem : Problem := ⟨target s, (targetRuntime p).adversaries⟩

/-- The proof of admissibility is exactly the one obtained by compiling
the input witness. -/
noncomputable def arrow (growth : Growth s) : publicProblem p ⟶ idealProblem p :=
  (⟨reduction s, preserves p, loss_of_growth s growth⟩ : Problem.Hom _ _)

theorem pull_bound (growth : Growth s) :
    (publicProblem p).bounded (fun i => romBound s i + error s i) family :=
  Problem.bounded_pull (arrow p growth) (romBound s) family (Logic.rom_premise _)

theorem pull_secure (growth : Growth s) (hk : ∀ᶠ i in Filter.atTop, i ≤ s.κ i) :
    (publicProblem p).secure family :=
  Problem.secure_pull (arrow p growth) family
    (SecureOnWithin.of_boundedBy (Logic.rom_premise _) (rom_negligible s growth hk))

variable {A : AdversaryFamily (source s) family} (w : (sourceRuntime p).Witness family A)

abbrev Output (s : Settings) (i : Nat) := Sample (s.κ i) (s.n i)

noncomputable def experiment (i : Nat) : PMF (Output s i) :=
  Physical.checked (s.initial i).toList (s.terminal i).toList
    ((wholeReduction p).mapWitness family A w).code (input i) (p.fuel i)

def elapsed {κ n : Nat} (o : Sample κ n) : Nat :=
  match o.1 with
  | some f => f.time + 1
  | none => 0

def accepts (s : Settings) (i : Nat) (o : Output s i) : Bool := wins (s.messageLimit i) o.2

/-- The same program gives an arrow retaining all samples and real times.
The bound is derived before applying any observation to the result. -/
noncomputable def timed (i : Nat) : TimedBudget.of Unit ⟶ TimedBudget.of (Output s i) :=
  (⟨fun _ => (experiment p w i).map (fun o => (o, elapsed o)), duration p i, by
    intro _ y hy
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨o, ho, rfl⟩ := hy
    obtain ⟨f, j, rfl, _, ht, _⟩ := Physical.emitted_resources p w i o ho
    exact ht⟩ : TimedBudget.Hom _ _)

theorem time_test (i : Nat) :
    Kernel.test (TimedBudget.Hom.kernel (timed p w i)) (fun o => o.2 ≤ duration p i) () = 1 :=
  (TimedKernel.within_iff_test _ (fun _ => duration p i)).mp
    (TimedBudget.Hom.bounded (timed p w i)) ()

/-- Any deterministic observer of the full record preserves the exact
elapsed time, even if its result and the elapsed time are correlated. -/
theorem observe_clock (i : Nat) {B : Type} (g : Output s i → B) :
    TimedBudget.Hom.kernel (timed p w i ≫ TimedBudget.observe g) () =
      (experiment p w i).map (fun o => (g o, elapsed o)) := by
  rw [TimedBudget.compose_observe]
  exact PMF.map_comp _ _ _

theorem cost_observe (i : Nat) {B : Type} (g : Output s i → B) :
    Multiplicative.toAdd (TimedBudget.cost.map (timed p w i ≫ TimedBudget.observe g)) =
      duration p i := rfl

theorem forget_clock (i : Nat) {B : Type} (g : Output s i → B) :
    (TimedBudget.forget ⋙ Timed.forget).map (timed p w i ≫ TimedBudget.observe g) =
      Kernel.state ((experiment p w i).map g) := by
  funext x
  change (TimedBudget.Hom.kernel (timed p w i ≫ TimedBudget.observe g) x).map Prod.fst = _
  cases x
  erw [observe_clock, PMF.map_comp]
  rfl

theorem forget_verdict (i : Nat) :
    (TimedBudget.forget ⋙ Timed.forget).map
      (timed p w i ≫ TimedBudget.observe (accepts s i)) =
      Kernel.state (romGame (s.messageLimit i) (merge s i (A i)).val) := by
  rw [forget_clock]
  exact congrArg Kernel.state (Physical.emitted_game p w i)

/-- Pull the indicator of success back along the stochastic arrow.
The result is the probability used in the concrete security reduction. -/
theorem expectation (i : Nat) :
    Stoch.expectations.map
      ((TimedBudget.forget ⋙ Timed.forget).map
        (timed p w i ≫ TimedBudget.observe (accepts s i))).op
      ({b : Bool | b = true}.indicator fun _ => 1) () =
      deviceSuccess p (link .simulate w.code) i := by
  rw [forget_clock]
  exact (eventProb_eq_wp ((experiment p w i).map (accepts s i)) (· = true)).symm

end Foundation.Symmetric.SecretPrefixMAC.Whole.Semantics
