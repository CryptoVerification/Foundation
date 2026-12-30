module

public import Foundation.Isogeny.GAHDH.Game

/-!
# From a roster to two independent challenge keys

All entries outside one honest pair are sampled locally. The two missing
decision predicates come from the double-sided search experiment. Averaging
over the independently refreshed entries gives the original distribution.
-/

@[expose] public section

namespace GAHDH

open Isogeny.Hashed Foundation.Probability FiatShamir
open scoped Classical ENNReal
noncomputable section

variable {Id H C G X W S : Type} [LinearOrder Id] [CommGroup G] [MulAction G X]
  {b q : Nat} (ρ : Roster H C Id)

/-- The two different positions of the ordered challenge pair. -/
def positions (p : Pair ρ) : Bool ↪ H where
  toFun t := if t then p.val.2 else p.val.1
  inj' := by
    have ne : p.val.1 ≠ p.val.2 := fun h => p.property.ne (congrArg (honest ρ) h)
    rintro (_ | _) (_ | _) <;> simp [ne, ne.symm]

/-- Applying a local function after a refresh is the same as refreshing its values. -/
private theorem natural {D U V : Type} (t : D ↪ H) (s : H → U) (c : D → U) (f : U → V) :
    (fun i => f (patch t s c i)) = patch t (fun i => f (s i)) (fun d => f (c d)) := by
  funext i
  unfold patch
  split <;> rfl

/-- Only two public points and two decision predicates are supplied.
The header of the output is public and checked together with the result. -/
abbrev Double (Id X : Type) :=
  (Bool → X) → (Bool → X → X → Bool) → PMF (Option (Input Id X))

/-- The target ordered header with an independently specified shared value. -/
def target (p : Pair ρ) (pk : Bool → X) (z : X) : Input Id X :=
  (((honest ρ p.val.1, pk false), (honest ρ p.val.2, pk true)), z)

variable [Fintype S] [Nonempty S] (x : X) (key : S → G)

/-- Double-sided strong computational group action Diffie–Hellman success.
The two seeds are independent coordinates of a uniform table. -/
def success (p : Pair ρ) (B : Double Id X) :=
  mean (uniform (Bool → S)) fun c =>
    let pk := fun t => key (c t) • x
    B pk (fun t => check (key (c t))) (some (target ρ p pk (key (c false) • pk true)))

/-- An experiment receiving all public keys and one decision predicate per user. -/
abbrev Observe (H Id X : Type) :=
  (H → X) → (H → X → X → Bool) → PMF (Option (Input Id X))

variable [Fintype H] (obs : Observe H Id X)

/-- Probability assigned to a specific pair in a full roster. -/
def observed (p : Pair ρ) (s : H → S) :=
  let g := key ∘ s
  obs (publish x g) (fun i => check (g i)) (some (test ρ x g p))

/-- Honest keys other than the distinguished pair are sampled independently. -/
def isolate (p : Pair ρ) : Double Id X := fun pk valid =>
  (uniform (H → S)).bind fun s =>
    obs (patch (positions ρ p) (publish x (key ∘ s)) pk)
      (patch (positions ρ p) (fun i => check (key (s i))) valid)

omit [Fintype H] [Fintype S] [Nonempty S] in
private theorem target_eq (p : Pair ρ) (s : H → S) (c : Bool → S) :
    test ρ x (key ∘ patch (positions ρ p) s c) p =
      target ρ p (fun t => key (c t) • x) (key (c false) • key (c true) • x) := by
  have a : patch (positions ρ p) s c p.val.1 = c false := patch_hit _ s c false
  have b : patch (positions ρ p) s c p.val.2 = c true := patch_hit _ s c true
  let g := key ∘ patch (positions ρ p) s c
  change (label ρ (publish x g) p, g p.val.1 • publish x g p.val.2) = _
  simp only [label, publish, g, Function.comp_apply, a, b, target]

theorem isolate_eq (p : Pair ρ) :
    mean (uniform (H → S)) (observed ρ x key obs p) =
      success ρ x key p (isolate ρ x key obs p) := by
  have h := refresh (positions ρ p) (fun (s : H → S) _ => observed ρ x key obs p s)
  apply h.trans
  unfold success
  have eq (s : H → S) (c : Bool → S) :
      observed ρ x key obs p (patch (positions ρ p) s c) =
        obs (patch (positions ρ p) (publish x (key ∘ s)) (fun t => key (c t) • x))
          (patch (positions ρ p) (fun i => check (key (s i))) (fun t => check (key (c t))))
          (some (target ρ p (fun t => key (c t) • x) (key (c false) • key (c true) • x))) := by
    unfold observed
    dsimp only
    rw [target_eq]
    have ep := natural (positions ρ p) s c (fun y => key y • x)
    have ev := natural (positions ρ p) s c (fun y => check (X := X) (key y))
    rw [← ev]
    exact congrArg (fun pk => obs pk _ _) ep
  simp_rw [eq]
  simp only [mean, Kernel.wp, Kernel.state, isolate, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro c
  apply tsum_congr
  intro s
  rw [mul_left_comm]
  congr 4; exact Subsingleton.elim _ _

variable [Fintype X] [Fintype Id] [Fintype W] [Fintype C]
  (A : Attack ρ X W b q)

/-- Isolate one honest pair in the measured GA-HDH game. -/
def pair (p : Pair ρ) : Double Id X := isolate ρ x key (measured ρ A) p

theorem pair_eq (p : Pair ρ) :
    mean (uniform (H → S)) (hit ρ x key A p) =
      success ρ x key p (pair ρ x key A p) :=
  isolate_eq ρ x key (measured ρ A) p

theorem reduction : (game ρ x key A).visits = ((q + 1 : Nat) : ℝ≥0∞) *
    ∑ p : Pair ρ, success ρ x key p (pair ρ x key A p) := by
  rw [visits]
  simp_rw [pair_eq]

end
end GAHDH
