module

public import Foundation.Crypto.Semantics.Procedure
public import Foundation.Probability.Predicate

/-!
# The category of kernels with elapsed time

Stochastic maps with a writer for elapsed transitions. The cost remains
jointly distributed with the result. Composition of machine procedures
additionally requires a physical handoff and a reachable budget bound.
-/

@[expose] public section

namespace Foundation.Probability

open CategoryTheory

universe u v w s

/-- A result together with the actual number of transitions. -/
abbrev TimedKernel (X Y : Type*) := Kernel X (Y × Nat)

namespace TimedKernel

noncomputable section
variable {W X Y Z : Type*}

def identity (X : Type*) : TimedKernel X X := fun x => PMF.pure (x, 0)

def follow (f : TimedKernel X Y) (g : TimedKernel Y Z) : TimedKernel X Z :=
  fun x => (f x).bind fun y => (g y.1).map fun z => (z.1, y.2 + z.2)

def forgetTime (f : TimedKernel X Y) : Kernel X Y := fun x => (f x).map Prod.fst

theorem identity_follow (f : TimedKernel X Y) : follow (identity X) f = f := by
  funext x
  simp only [follow, identity, PMF.pure_bind, Nat.zero_add]
  exact PMF.map_id _

theorem follow_identity (f : TimedKernel X Y) : follow f (identity Y) = f := by
  funext x
  simp only [follow, identity, PMF.pure_map, Nat.add_zero]
  exact PMF.bind_pure _

theorem follow_assoc (f : TimedKernel W X) (g : TimedKernel X Y) (h : TimedKernel Y Z) :
    follow (follow f g) h = follow f (follow g h) := by
  funext x
  simp only [follow, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.map_bind,
    PMF.map_comp, Nat.add_assoc]

theorem forget_follow (f : TimedKernel X Y) (g : TimedKernel Y Z) :
    forgetTime (follow f g) = Kernel.seq (forgetTime f) (forgetTime g) := by
  funext x
  simp only [forgetTime, follow, Kernel.seq, PMF.map_bind, PMF.map_comp, PMF.bind_map,
    Function.comp_def]

/-- A worst-case bound on the joint law, possibly varying with the input. -/
def Within (f : TimedKernel X Y) (budget : X → Nat) : Prop :=
  ∀ x, Kernel.sure f (fun y => y.2 ≤ budget x) x

theorem within_iff_test (f : TimedKernel X Y) (budget : X → Nat) :
    Within f budget ↔ ∀ x, Kernel.test f (fun y => y.2 ≤ budget x) x = 1 :=
  forall_congr' fun x => Kernel.sure_iff_test f _ x

theorem Within.follow {f : TimedKernel X Y} {g : TimedKernel Y Z}
    {a : X → Nat} {b : Y → Nat} (hf : Within f a) (hg : Within g b)
    (cap : X → Nat) (hc : ∀ x y, y ∈ (forgetTime f x).support → b y ≤ cap x) :
    Within (TimedKernel.follow f g) (fun x => a x + cap x) := by
  intro x
  apply (Kernel.sure_bind (f x)
    (fun y => (g y.1).map fun z => (z.1, y.2 + z.2)) (fun z => z.2 ≤ a x + cap x)).mpr
  intro y hy
  apply (Kernel.sure_map (g y.1) (fun z => (z.1, y.2 + z.2))
    (fun z => z.2 ≤ a x + cap x)).mpr
  intro w hw
  have hmem : y.1 ∈ (forgetTime f x).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
  exact Nat.add_le_add (hf _ _ hy) ((hg _ _ hw).trans (hc _ _ hmem))

end
end TimedKernel

structure Timed where
  carrier : Type u

namespace Timed
noncomputable section

instance category : Category Timed.{u} where
  Hom X Y := TimedKernel X.carrier Y.carrier
  id X := TimedKernel.identity X.carrier
  comp := TimedKernel.follow
  id_comp := TimedKernel.identity_follow
  comp_id := TimedKernel.follow_identity
  assoc := TimedKernel.follow_assoc

/-- Only the observer choosing this functor loses the cost information. -/
def forget : Timed.{u} ⥤ Stoch.{u} where
  obj X := Stoch.of X.carrier
  map := TimedKernel.forgetTime
  map_id _ := funext fun _ => PMF.pure_map _ _
  map_comp := TimedKernel.forget_follow

end
end Timed

namespace TimedExecution.Procedure

variable {S : Type s} {step : S → PMF S} {X : Type u} {Y : Type v} {Z : Type w}

theorem forget_cost (P : Procedure step X Y) :
    TimedKernel.forgetTime P.costed = P.semantics := funext P.correct

theorem within_cost (P : Procedure step X Y) : TimedKernel.Within P.costed P.budget := P.bounded

/-- Retain the intermediate value for the physical exit and the subsequent
observation. Its projection recovers ordinary timed composition. -/
noncomputable def keepInput (Q : Procedure step Y Z) : TimedKernel Y (Y × Z) :=
  fun y => (Q.costed y).map fun z => ((y, z.1), z.2)

variable (P : Procedure step X Y) (Q : Procedure step Y Z)
  (handoff : ∀ x y, y ∈ (P.semantics x).support → Q.entry y = P.exit x y)
  (cap : X → Nat) (bound : ∀ x y, y ∈ (P.semantics x).support → Q.budget y ≤ cap x)

theorem seq_costed :
    (P.seq Q handoff cap bound).costed = TimedKernel.follow P.costed Q.keepInput := by
  funext x
  simp only [seq, TimedKernel.follow, keepInput, PMF.map_comp, Function.comp_def]

theorem seq_project :
    (fun x => ((P.seq Q handoff cap bound).costed x).map (fun z => (z.1.2, z.2))) =
      TimedKernel.follow P.costed Q.costed := by
  funext x
  simp only [seq, TimedKernel.follow, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem seq_semantics :
    (P.seq Q handoff cap bound).semantics = Kernel.seq P.semantics
      (TimedKernel.forgetTime Q.keepInput) := by
  rw [← forget_cost, seq_costed, TimedKernel.forget_follow, forget_cost]

include bound in
theorem seq_bound :
    TimedKernel.Within (TimedKernel.follow P.costed Q.costed) (fun x => P.budget x + cap x) :=
  P.within_cost.follow Q.within_cost cap (by rw [forget_cost]; exact bound)

end TimedExecution.Procedure
end Foundation.Probability
