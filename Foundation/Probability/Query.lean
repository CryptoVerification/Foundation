module

public import Foundation.Probability.Discrete

/-!
# Adaptive queries with private randomness

A query tree describes the requests a computation may make and how it reacts to each reply.
Only the interpreter receives the answering function. The result can carry a transcript or
another tree into a later phase, which will use that phase's interpreter.

Local draws may use any discrete law. A pathwise budget counts requests, including rejected
requests, independently of the size of the local computations.
-/

@[expose] public section

namespace Foundation.Probability

/-- Well-founded interaction with a deterministic oracle and arbitrary local PMF draws. -/
inductive Query (Q R X : Type) : Type 1 where
  /-- Return the final value. -/
  | done (value : X)
  /-- Send one request and continue with its answer. -/
  | ask (request : Q) (next : R → Query Q R X)
  /-- Sample private randomness. -/
  | draw {Y : Type} (law : PMF Y) (next : Y → Query Q R X)

namespace Query

variable {Q R X Y Q' R' : Type}

/-- Draw from a law without making any request. -/
def sample (law : PMF X) : Query Q R X := .draw law .done

/-- Request one answer. -/
def request (q : Q) : Query Q R R := .ask q .done

/-- Substitute a continuation at each successful leaf. -/
def bind (p : Query Q R X) (f : X → Query Q R Y) : Query Q R Y :=
  match p with
  | .done x => f x
  | .ask q k => .ask q fun r => (k r).bind f
  | .draw law k => .draw law fun x => (k x).bind f

instance : Monad (Query Q R) where
  pure := done
  bind := bind

instance : LawfulMonad (Query Q R) := LawfulMonad.mk' _
  (id_map := by
    intro X p
    change p.bind done = p
    induction p with
    | done => rfl
    | ask _ _ ih => simp [bind, ih]
    | draw _ _ ih => simp [bind, ih])
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := by
    intro X Y Z p f g
    change (p.bind f).bind g = p.bind fun x => (f x).bind g
    induction p with
    | done => rfl
    | ask _ _ ih => simp [bind, ih]
    | draw _ _ ih => simp [bind, ih])

/-- Interpret a tree with the answering function for this phase. -/
noncomputable def run (p : Query Q R X) (answer : Q → R) : PMF X :=
  match p with
  | .done x => PMF.pure x
  | .ask q k => (k (answer q)).run answer
  | .draw law k => law.bind fun x => (k x).run answer

@[simp] theorem run_pure (x : X) (answer : Q → R) :
    (pure x : Query Q R X).run answer = PMF.pure x := rfl

@[simp] theorem run_sample (law : PMF X) (answer : Q → R) :
    (sample law).run answer = law := by
  simp [sample, run]

@[simp] theorem run_request (q : Q) (answer : Q → R) :
    (request q).run answer = PMF.pure (answer q) := rfl

@[simp] theorem run_bind (p : Query Q R X) (f : X → Query Q R Y) (answer : Q → R) :
    (p >>= f).run answer = (p.run answer).bind fun x => (f x).run answer := by
  change (p.bind f).run answer = _
  induction p with
  | done => simp [bind, run]
  | ask _ _ ih => simp [bind, run, ih]
  | draw _ _ ih => simp [bind, run, ih, PMF.bind_bind]

@[simp] theorem run_map (p : Query Q R X) (f : X → Y) (answer : Q → R) :
    (f <$> p).run answer = (p.run answer).map f := by
  rw [← bind_pure_comp, run_bind]
  rfl

/-- Replace each request by a program over a different interface. -/
def handle (p : Query Q R X) (f : Q → Query Q' R' R) : Query Q' R' X :=
  match p with
  | .done x => .done x
  | .ask q k => f q >>= fun r => (k r).handle f
  | .draw law k => .draw law fun x => (k x).handle f

/-- A correct simulation of each request gives the same law for every adaptive program. -/
theorem run_handle (p : Query Q R X) (f : Q → Query Q' R' R) (answer : Q' → R')
    (original : Q → R) (h : ∀ q, (f q).run answer = PMF.pure (original q)) :
    (p.handle f).run answer = p.run original := by
  induction p with
  | done => rfl
  | ask _ _ ih => simp [handle, run, h, ih]
  | draw _ _ ih => simp [handle, run, ih]

/-- Every branch makes at most the given number of requests. -/
def Bounded (p : Query Q R X) (n : Nat) : Prop :=
  match p with
  | .done _ => True
  | .ask _ k => 0 < n ∧ ∀ r, (k r).Bounded (n - 1)
  | .draw _ k => ∀ x, (k x).Bounded n

@[simp] theorem bounded_pure (x : X) (n : Nat) :
    (pure x : Query Q R X).Bounded n := trivial

@[simp] theorem bounded_sample (law : PMF X) (n : Nat) :
    (sample law : Query Q R X).Bounded n := fun _ => trivial

@[simp] theorem bounded_request (q : Q) :
    (request q : Query Q R R).Bounded 1 := ⟨Nat.zero_lt_one, fun _ => trivial⟩

variable {p : Query Q R X} {n m : Nat}

/-- Zero requests make the result independent of the answering function. -/
theorem Bounded.run_eq (hp : p.Bounded 0) (f g : Q → R) : p.run f = p.run g := by
  induction p with
  | done => rfl
  | ask => simp [Bounded] at hp
  | draw _ _ ih => simp [run, fun x => ih x (hp x)]

/-- Increasing a budget preserves admissibility. -/
theorem Bounded.mono (hp : p.Bounded n) (h : n ≤ m) : p.Bounded m := by
  induction p generalizing n m with
  | done => trivial
  | ask _ _ ih =>
    exact ⟨lt_of_lt_of_le hp.1 h, fun r => ih r (hp.2 r) (Nat.sub_le_sub_right h _)⟩
  | draw _ _ ih => exact fun x => ih x (hp x) h

/-- Sequential programs add their request budgets. -/
theorem Bounded.bind {f : X → Query Q R Y} (hp : p.Bounded n)
    (hf : ∀ x, (f x).Bounded m) : (p >>= f).Bounded (n + m) := by
  change (p.bind f).Bounded _
  induction p generalizing n with
  | done x => exact (hf x).mono (Nat.le_add_left _ _)
  | ask q k ih =>
    obtain ⟨hn, hk⟩ := hp
    exact ⟨by omega, fun r => (ih r (hk r)).mono (by omega)⟩
  | draw _ _ ih => exact fun x => ih x (hp x)

/-- Changing the output type does not consume requests. -/
theorem Bounded.map (hp : p.Bounded n) (f : X → Y) : (f <$> p).Bounded n := by
  rw [← bind_pure_comp]
  exact hp.bind (m := 0) (fun _ => bounded_pure _ 0)

/-- A handler using at most one request for each original request preserves the budget. -/
theorem Bounded.handle {f : Q → Query Q' R' R} (hp : p.Bounded n)
    (hf : ∀ q, (f q).Bounded 1) : (p.handle f).Bounded n := by
  induction p generalizing n with
  | done => trivial
  | ask q _ ih =>
    obtain ⟨hn, hk⟩ := hp
    exact ((hf q).bind (fun r => ih r (hk r))).mono (by omega)
  | draw _ _ ih => exact fun x => ih x (hp x)

end Query

end Foundation.Probability
