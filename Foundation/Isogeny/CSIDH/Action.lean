module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Signed class group walks

Each direction of a prime-degree step has a local specification. The induced action
of an entire signed vector and the agreement of both parties are derived below.
-/

@[expose] public section

namespace CSIDH

/-- Each coordinate represents an integer between `-m` and `m`, inclusively. -/
abbrev Secret (d m : ℕ) := Fin d → Fin (2 * m + 1)

variable {d m : ℕ} {G X A : Type} [CommGroup G] [MulAction G X]

/-- Center the nonnegative index at zero. -/
def exponent (e : Secret d m) (i : Fin d) : ℤ := (e i).val - (m : ℤ)

theorem exponent_bounds (e : Secret d m) (i : Fin d) :
    -(m : ℤ) ≤ exponent e i ∧ exponent e i ≤ m := by
  unfold exponent
  have := (e i).isLt
  omega

/-- Product of the selected ideal classes, retaining multiplicity. -/
def classOf (g : Fin d → G) (e : Secret d m) :=
  ((List.finRange d).map fun i => g i ^ exponent e i).prod

/-- Prime classes, a starting curve and implementations of one step in each direction. -/
structure Action (G X : Type) [CommGroup G] [MulAction G X] (d : ℕ) where
  /-- Starting curve. -/
  base : X
  /-- Ideal classes of the split primes in the chosen order. -/
  prime : Fin d → G
  /-- One positive prime step. -/
  forward : Fin d → X → X
  /-- One negative prime step. -/
  backward : Fin d → X → X
  /-- Correctness on the domain of admissible curves. -/
  positive : ∀ i x, forward i x = prime i • x
  /-- The reverse step acts by the inverse class. -/
  negative : ∀ i x, backward i x = (prime i)⁻¹ • x

namespace Action

variable (P : Action G X d)

/-- Execute the requested number of steps, choosing the direction from the sign. -/
def move (i : Fin d) (z : ℤ) (x : X) : X :=
  if z < 0 then (P.backward i)^[z.natAbs] x else (P.forward i)^[z.natAbs] x

theorem move_eq (i : Fin d) (z : ℤ) (x : X) :
    P.move i z x = P.prime i ^ z • x := by
  have pos : P.forward i = (P.prime i • ·) := funext (P.positive i)
  have neg : P.backward i = ((P.prime i)⁻¹ • ·) := funext (P.negative i)
  cases z with
  | ofNat n => simp [move, pos, smul_iterate]
  | negSucc n =>
    simp [move, neg, smul_iterate, zpow_negSucc, inv_pow, pow_succ, mul_smul]
    rw [← mul_smul, mul_comm, mul_smul]

/-- Walk in index order, starting from any admissible curve. -/
def walk (e : Secret d m) (x : X) :=
  (List.finRange d).foldl (fun y i => P.move i (exponent e i) y) x

theorem walk_eq (e : Secret d m) (x : X) :
    P.walk e x = classOf P.prime e • x := by
  unfold walk classOf
  generalize List.finRange d = l
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih, move_eq, ← mul_smul, mul_comm, List.map_cons, List.prod_cons]

/-- The public curve of a private vector. -/
def key (e : Secret d m) := P.walk e P.base

/-- The two directions agree for every secret pair, including the identity. -/
theorem agreement {n : ℕ} (a : Secret d m) (b : Secret d n) :
    P.walk a (P.key b) = P.walk b (P.key a) := by
  simp only [key, walk_eq, ← mul_smul, mul_comm (classOf P.prime a)]

end Action

/-- A canonical coefficient for each admissible curve, with a partial decoder. -/
structure Codec (X A : Type) where
  /-- Wire representation of a valid public curve. -/
  encode : X → A
  /-- Reject coefficients outside the admissible set. -/
  decode : A → Option X
  /-- Every honest coefficient is accepted. -/
  complete : ∀ x, decode (encode x) = some x
  /-- Accepted coefficients are canonical. -/
  sound : ∀ a x, decode a = some x → encode x = a

variable (P : Action G X d) (C : Codec X A)

/-- Validate the coefficient before applying the private walk. -/
def derive (e : Secret d m) (a : A) : Option A :=
  (C.decode a).map fun x => C.encode (P.walk e x)

/-- Validation fails exactly on nonrepresentable coefficients. -/
theorem reject (e : Secret d m) (a : A) :
    derive P C e a = none ↔ a ∉ Set.range C.encode := by
  constructor
  · rintro h ⟨x, rfl⟩
    simp [derive, C.complete] at h
  · intro h
    unfold derive
    cases he : C.decode a with
    | none => rfl
    | some x => exact (h ⟨x, C.sound a x he⟩).elim

/-- Agreement on a successfully decoded shared coefficient. -/
theorem correct {n : ℕ} (a : Secret d m) (b : Secret d n) :
    ∃ s, derive P C a (C.encode (P.key b)) = some s ∧
      derive P C b (C.encode (P.key a)) = some s := by
  exact ⟨C.encode (P.walk a (P.key b)), by simp [derive, C.complete],
    by simp [derive, C.complete, P.agreement b a]⟩

end CSIDH
