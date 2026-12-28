module

public import Foundation.Crypto.Semantics.Probability.ContextualEquivalence
public import Foundation.Oracle.Program

/-!
# Local simulation in oracle contexts

A local simulation can relate distributions of private states conditional
on the public history. This also covers fresh draws from one initial table.
A step exposes one common response, then retains a pair of related laws.
The control index either counts down a query allowance or permits all calls.
No statement about evaluator time is implicit in this semantics.
-/

@[expose] public section

namespace CryptoOracle.ContextualTransform
open Foundation.Probability

variable {Q A X Y B V : Type*}

/-- Factor one round through the public response and two conditional state
laws. The mixing variable is private, only its response is passed to the caller. -/
structure Round (I : PMF X → PMF Y → Prop) (p : PMF (X × A)) (q : PMF (Y × A)) where
  common : PMF (A × PMF X × PMF Y)
  left : p = common.bind fun z => z.2.1.map fun x => (x, z.1)
  right : q = common.bind fun z => z.2.2.map fun y => (y, z.1)
  related : ∀ z ∈ common.support, I z.2.1 z.2.2

theorem Round.bind {I : PMF X → PMF Y → Prop} {p : PMF (X × A)} {q : PMF (Y × A)}
    (h : Round I p q) {S : B → V → Prop} {f : Kernel (X × A) B} {g : Kernel (Y × A) V}
    (tail : ∀ a μ ν, I μ ν →
      RelLift S (μ.bind fun x => f (x, a)) (ν.bind fun y => g (y, a))) :
    RelLift S (p.bind f) (q.bind g) := by
  simp only [h.left, h.right, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply (RelLift.eq_iff.mpr (Eq.refl h.common)).bind
  rintro z hz _ _ rfl
  exact tail z.1 z.2.1 z.2.2 (h.related z hz)

/-- A pointwise coupling yields the special case of Dirac conditional laws. -/
theorem Round.of_coupling {I : PMF X → PMF Y → Prop} {p : PMF (X × A)} {q : PMF (Y × A)}
    (h : RelLift (fun x y => x.2 = y.2 ∧ I (PMF.pure x.1) (PMF.pure y.1)) p q) :
    Nonempty (Round I p q) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨c.joint.map (fun z => (z.1.2, PMF.pure z.1.1, PMF.pure z.2.1)), ?_, ?_, ?_⟩⟩
  · simp only [PMF.bind_map, Function.comp_def, PMF.pure_map]
    exact c.left.symm
  · simp only [PMF.bind_map, Function.comp_def, PMF.pure_map]
    refine c.right.symm.trans ?_
    exact bind_congr_of_support c.joint (Kernel.det Prod.snd) _
      (fun z hz => by simp only [Kernel.det, (hc z hz).1])
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hc w hw).2

/-- A disabled query has no successor. Internal coins spend no queries. -/
def Allows (next : Nat → Option Nat) : Program Q A B → Nat → Prop
  | .done _, _ => True
  | .query _ k, n => ∃ m, next n = some m ∧ ∀ a, Allows next (k a) m
  | .coin k, n => ∀ bit, Allows next (k bit) n

def spend : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

theorem allows_spend {p : Program Q A B} {n : Nat} :
    Allows spend p n ↔ p.BoundedQueries n := by
  induction p generalizing n with
  | done => exact ⟨fun _ => .done _ _, fun _ => trivial⟩
  | query request k ih =>
    cases n with
    | zero => exact ⟨by simp [Allows, spend], fun h => by cases h⟩
    | succ n =>
      simp only [Allows, spend, Option.some.injEq]
      constructor
      · rintro ⟨_, rfl, h⟩
        exact .query _ _ _ (fun a => (ih a).mp (h a))
      · intro h
        cases h with
        | query _ _ _ h => exact ⟨n, rfl, fun a => (ih a).mpr (h a)⟩
  | coin k ih =>
    rw [Allows]
    exact ⟨fun h => .coin _ _ (fun a => (ih a).mp (h a)),
      fun h => by cases h with | coin _ _ h => exact fun a => (ih a).mpr (h a)⟩

theorem allows_all (p : Program Q A B) (n : Nat) : Allows some p n := by
  induction p with
  | done => trivial
  | query request k ih => exact ⟨n, rfl, ih⟩
  | coin k ih => exact ih

/-- The invariant is checked on laws before the next call. At termination
it must realize the required relation on actual final states. -/
structure Contract (left : Oracle Q A X) (right : Oracle Q A Y)
    (next : Nat → Option Nat) (S : X → Y → Prop) where
  invariant : Nat → PMF X → PMF Y → Prop
  stop : ∀ n μ ν, invariant n μ ν → RelLift S μ ν
  step : ∀ n m, next n = some m → ∀ μ ν, invariant n μ ν → ∀ request,
    Nonempty (Round (invariant m) (μ.bind fun x => left x request)
      (ν.bind fun y => right y request))

noncomputable def runFrom (oracle : Oracle Q A X) (μ : PMF X) (p : Program Q A B) :=
  μ.bind fun x => p.run oracle x

def Related (S : X → Y → Prop) (x : Outcome Q A B X) (y : Outcome Q A B Y) : Prop :=
  x.result = y.result ∧ x.trace = y.trace ∧ S x.state y.state

variable {left : Oracle Q A X} {right : Oracle Q A Y}
  {next : Nat → Option Nat} {S : X → Y → Prop}
  {μ : PMF X} {ν : PMF Y} {n : Nat} {p : Program Q A B}

/-- Lift an ordinary local state invariant to a distributional contract.
The caller may start from any joint law supported on related states. -/
def pointwise (R : Nat → X → Y → Prop)
    (final : ∀ n x y, R n x y → S x y)
    (keep : ∀ n m, next n = some m → ∀ x y, R n x y → ∀ request,
      RelLift (fun u v => u.2 = v.2 ∧ R m u.1 v.1)
        (left x request) (right y request)) : Contract left right next S where
  invariant n := RelLift (R n)
  stop := by
    rintro n _ _ ⟨c, hc⟩
    exact ⟨c, fun z hz => final n _ _ (hc z hz)⟩
  step := by
    intro n m h μ ν rel request
    apply Round.of_coupling
    apply rel.bind
    intro x _ y _ hxy
    obtain ⟨c, hc⟩ := keep n m h x y hxy request
    exact ⟨c, fun z hz => ⟨(hc z hz).1, RelLift.pure (hc z hz).2⟩⟩

private theorem query_law (o : Oracle Q A X) (μ : PMF X) (request : Q)
    (k : A → Program Q A B) :
    runFrom o μ (.query request k) =
      (μ.bind fun x => o x request).bind (fun z =>
        ((k z.2).run o z.1).map fun x => { x with trace := (request, z.2) :: x.trace }) := by
  simp only [runFrom, Program.run, PMF.bind_bind]

private theorem coin_law (o : Oracle Q A X) (μ : PMF X) (k : Bool → Program Q A B) :
    runFrom o μ (.coin k) = sampleBit.bind (fun b => runFrom o μ (k b)) := by
  simp only [runFrom, Program.run]
  exact PMF.bind_comm _ _ _

theorem Contract.run (C : Contract left right next S)
    (initial : C.invariant n μ ν) (allowed : Allows next p n) :
    RelLift (Related S) (runFrom left μ p) (runFrom right ν p) := by
  induction p generalizing n μ ν with
  | done b =>
    simp only [runFrom, Program.run]
    exact (C.stop n _ _ initial).map (S := Related (Q := Q) (A := A) (B := B) S)
      (fun x => ⟨b, x, []⟩) (fun y => ⟨b, y, []⟩)
      (fun _ _ h => ⟨rfl, rfl, h⟩)
  | query request k ih =>
    rw [query_law, query_law]
    obtain ⟨m, hm, hk⟩ := allowed
    obtain ⟨round⟩ := C.step n m hm μ ν initial request
    apply round.bind
    intro a u v huv
    have tail := ih a huv (hk a)
    have lifted := tail.map (S := Related (Q := Q) (A := A) (B := B) S)
      (fun x => { x with trace := (request, a) :: x.trace })
      (fun y => { y with trace := (request, a) :: y.trace })
      (fun _ _ h => ⟨h.1, congrArg (List.cons (request, a)) h.2.1, h.2.2⟩)
    simpa only [runFrom, PMF.map_bind] using lifted
  | coin k ih =>
    rw [coin_law, coin_law]
    apply (RelLift.eq_iff.mpr (Eq.refl sampleBit)).bind
    rintro b _ _ _ rfl
    exact ih b initial (allowed b)

/-- Clients may see the complete transcript and any jointly permitted state view. -/
theorem Contract.observe (C : Contract left right next S)
    (initial : C.invariant n μ ν) (allowed : Allows next p n)
    (l : Outcome Q A B X → V) (r : Outcome Q A B Y → V)
    (view : ∀ x y, Related S x y → l x = r y) :
    ContextualEquivalence (runFrom left μ p) (runFrom right ν p) l r :=
  ContextualEquivalence.of_relation (C.run initial allowed) view

theorem Contract.bounded (C : Contract left right spend S)
    (initial : C.invariant n μ ν) (bound : p.BoundedQueries n) :
    ContextualEquivalence (runFrom left μ p) (runFrom right ν p)
      (fun x => (x.result, x.trace)) (fun y => (y.result, y.trace)) :=
  C.observe initial (allows_spend.mpr bound) _ _ fun _ _ h => Prod.ext h.1 h.2.1

end CryptoOracle.ContextualTransform
