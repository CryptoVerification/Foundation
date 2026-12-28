module

public import Foundation.Crypto.Semantics.TimedCategory
public import Mathlib.CategoryTheory.SingleObj

/-!
# The category of timed kernels with budgets

A compositional upper bound and the joint law of output and elapsed
time give two functorial observations of the same arrow. The supplied
bound may include slack, even if the bounds on both factors are optimal.
-/

@[expose] public section

namespace Foundation.Probability

open CategoryTheory
universe u s

theorem TimedKernel.Within.mono {X Y : Type*} {f : TimedKernel X Y} {a b : X → Nat}
    (ha : Within f a) (h : ∀ x, a x ≤ b x) : Within f b :=
  fun x y hy => (ha x y hy).trans (h x)

structure TimedBudget where
  carrier : Type u

namespace TimedBudget
noncomputable section

def of (X : Type u) : TimedBudget := ⟨X⟩

structure Hom (X Y : TimedBudget.{u}) where
  kernel : TimedKernel X.carrier Y.carrier
  cap : Nat
  bounded : TimedKernel.Within kernel (fun _ => cap)

variable {X Y Z : TimedBudget.{u}}

@[ext] theorem Hom.ext {f g : Hom X Y} (hk : f.kernel = g.kernel) (hc : f.cap = g.cap) :
    f = g := by
  cases f
  cases g
  congr

def identity (X : TimedBudget.{u}) : Hom X X where
  kernel := TimedKernel.identity X.carrier
  cap := 0
  bounded := by
    intro x y hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact Nat.le_refl _

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  kernel := TimedKernel.follow f.kernel g.kernel
  cap := f.cap + g.cap
  bounded := f.bounded.follow g.bounded (fun _ => g.cap) (fun _ _ _ => Nat.le_refl _)

instance category : Category TimedBudget.{u} where
  Hom := Hom
  id := identity
  comp := compose
  id_comp f := Hom.ext (TimedKernel.identity_follow f.kernel) (Nat.zero_add f.cap)
  comp_id f := Hom.ext (TimedKernel.follow_identity f.kernel) (Nat.add_zero f.cap)
  assoc f g h := Hom.ext (TimedKernel.follow_assoc f.kernel g.kernel h.kernel)
    (Nat.add_assoc f.cap g.cap h.cap)

def forget : TimedBudget.{u} ⥤ Timed.{u} where
  obj X := ⟨X.carrier⟩
  map := Hom.kernel
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The additive monoid of natural numbers viewed as a one-object category. -/
def cost : TimedBudget.{u} ⥤ SingleObj (Multiplicative Nat) where
  obj _ := SingleObj.star _
  map f := Multiplicative.ofAdd (Hom.cap f)
  map_id _ := rfl
  map_comp f g := congrArg Multiplicative.ofAdd (Nat.add_comm (Hom.cap f) (Hom.cap g))

theorem eq_iff {f g : X ⟶ Y} :
    f = g ↔ forget.map f = forget.map g ∧ cost.map f = cost.map g :=
  ⟨fun h => by subst g; exact ⟨rfl, rfl⟩, fun h => Hom.ext h.1 (congrArg Multiplicative.toAdd h.2)⟩

/-- A relaxation may change only the bound. -/
def weaken (f : X ⟶ Y) (n : Nat) (h : Hom.cap f ≤ n) : X ⟶ Y :=
  (⟨Hom.kernel f, n, (Hom.bounded f).mono fun _ => h⟩ : Hom X Y)

theorem forget_weaken (f : X ⟶ Y) (n : Nat) (h : Hom.cap f ≤ n) :
    forget.map (weaken f n h) = forget.map f := rfl

theorem weaken_comp (f : X ⟶ Y) (g : Y ⟶ Z) {n m : Nat}
    (hf : Hom.cap f ≤ n) (hg : Hom.cap g ≤ m) :
    weaken f n hf ≫ weaken g m hg = weaken (f ≫ g) (n + m) (Nat.add_le_add hf hg) := rfl

/-- A deterministic change of the observed value consumes no transitions. -/
def observe {A B : Type u} (p : A → B) : of A ⟶ of B :=
  (⟨fun x => PMF.pure (p x, 0), 0, by
    intro x y hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact Nat.le_refl _⟩ : Hom (of A) (of B))

theorem compose_observe {A B C : Type u} (f : of A ⟶ of B) (p : B → C) (x : A) :
    Hom.kernel (f ≫ observe p) x =
      (Hom.kernel f x).map (fun y => (p y.1, y.2)) := by
  change TimedKernel.follow (Hom.kernel f) (fun y => PMF.pure (p y, 0)) x = _
  simp only [TimedKernel.follow, PMF.pure_map, Nat.add_zero]
  rfl

def observations : Type u ⥤ TimedBudget.{u} where
  obj := of
  map f := observe f
  map_id _ := rfl
  map_comp f g := by
    refine Hom.ext ?_ rfl
    funext x
    erw [compose_observe]
    simp only [observe, PMF.pure_map]
    rfl

/-- The declared budget bounds the running time for every input. -/
theorem cap_exists (f : X ⟶ Y) :
    ∃ n : Nat, TimedKernel.Within (Hom.kernel f) (fun _ => n) :=
  ⟨Hom.cap f, Hom.bounded f⟩

open Classical in
/-- The least uniform bound for the actual joint law. -/
def tight (f : X ⟶ Y) : X ⟶ Y :=
  (⟨Hom.kernel f, Nat.find (cap_exists f), Nat.find_spec (cap_exists f)⟩ : Hom X Y)

theorem tight_le (f : X ⟶ Y) {n : Nat}
    (h : TimedKernel.Within (Hom.kernel f) (fun _ => n)) :
    Hom.cap (tight f) ≤ n := by
  classical
  exact Nat.find_min' (cap_exists f) h

theorem tight_iff (f : X ⟶ Y) (n : Nat) :
    Hom.cap (tight f) ≤ n ↔ ∀ x, Kernel.test (Hom.kernel f) (fun y => y.2 ≤ n) x = 1 := by
  rw [← TimedKernel.within_iff_test _ (fun _ => n)]
  exact ⟨fun h => (Hom.bounded (tight f)).mono fun _ => h, tight_le f⟩

theorem tighten (f : X ⟶ Y) :
    weaken (tight f) (Hom.cap f) (tight_le f (Hom.bounded f)) = f := rfl

theorem tight_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.cap (tight (f ≫ g)) ≤ Hom.cap (tight f) + Hom.cap (tight g) :=
  tight_le _ (Hom.bounded (tight f ≫ tight g))

/-- An unreachable input may be the only one that needs the full budget. -/
theorem strict_composition :
    ∃ (f : of Unit ⟶ of Bool) (g : of Bool ⟶ of Bool),
      Hom.cap (tight (f ≫ g)) < Hom.cap (tight f) + Hom.cap (tight g) := by
  let f := observe (fun _ : Unit => true)
  let g : Hom (of Bool) (of Bool) := ⟨fun b : Bool => PMF.pure (b, if b then 0 else 1), 1, by
    intro b y h
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
    cases b <;> decide⟩
  refine ⟨f, g, ?_⟩
  have hi : 1 ≤ Hom.cap (tight g) :=
    Hom.bounded (tight g) false (false, 1) ((PMF.mem_support_pure_iff _ _).mpr rfl)
  have lo : Hom.cap (tight (f ≫ g)) ≤ 0 := by
    apply tight_le
    intro x y h
    change y ∈ (TimedKernel.follow (Hom.kernel f) g.kernel x).support at h
    simp only [f, g, observe, TimedKernel.follow, PMF.pure_bind, PMF.pure_map,
      PMF.mem_support_pure_iff] at h
    subst y
    exact Nat.le_refl _
  exact Nat.lt_of_le_of_lt lo (Nat.add_pos_right _ hi)

end
end TimedBudget

namespace TimedExecution.Procedure
open TimedBudget

variable {S : Type s} {step : S → PMF S} {X Y Z : Type u}

/-- A uniform cap on an input-dependent contract yields a budgeted arrow. -/
noncomputable def budgeted (P : Procedure step X Y) (n : Nat) (h : ∀ x, P.budget x ≤ n) :
    of X ⟶ of Y :=
  (⟨P.costed, n, P.within_cost.mono h⟩ : Hom (of X) (of Y))

theorem budgeted_semantics (P : Procedure step X Y) (n : Nat) (h : ∀ x, P.budget x ≤ n) :
    (TimedBudget.forget ⋙ Timed.forget).map (P.budgeted n h) = P.semantics := P.forget_cost

/-- The cap licenses a continuation on the original machine at every
larger horizon. The actual elapsed time determines the remaining steps. -/
theorem budgeted_run (P : Procedure step X Y) (n : Nat) (h : ∀ x, P.budget x ≤ n)
    (x : X) (t : Nat) (ht : n ≤ t) :
    eval step t (P.entry x) =
      (Hom.kernel (P.budgeted n h) x).bind
        (fun y => eval step (t - y.2) (P.exit x y.1)) :=
  P.law x t ((h x).trans ht)

variable (P : Procedure step X Y) (Q : Procedure step Y Z)
  (handoff : ∀ x y, y ∈ (P.semantics x).support → Q.entry y = P.exit x y)

/-- Physical composition retains the intermediate result for the exit state. -/
theorem budgeted_seq {n m : Nat} (hp : ∀ x, P.budget x ≤ n) (hq : ∀ y, Q.budget y ≤ m) :
    (P.seq Q handoff (fun _ => m) (fun _ y _ => hq y)).budgeted (n + m)
      (fun x => Nat.add_le_add (hp x) (Nat.le_refl _)) =
    P.budgeted n hp ≫ Q.remember.budgeted m hq :=
  Hom.ext (P.seq_costed Q handoff (fun _ => m) (fun _ y _ => hq y)) rfl

/-- Only a bound on reachable inputs to Q is needed for the projected law.
The physical handoff is checked before erasing the intermediate output. -/
theorem budgeted_seq_project (cap : X → Nat)
    (bound : ∀ x y, y ∈ (P.semantics x).support → Q.budget y ≤ cap x)
    (n : Nat) (h : ∀ x, P.budget x + cap x ≤ n) :
    Hom.kernel ((P.seq Q handoff cap bound).budgeted n h ≫ observe Prod.snd) =
      TimedKernel.follow P.costed Q.costed := by
  funext x
  erw [compose_observe]
  exact congrFun (P.seq_project Q handoff cap bound) x

end TimedExecution.Procedure
end Foundation.Probability
