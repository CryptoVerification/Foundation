module

public import Foundation.Isogeny.ThetaCGL.Legendre

/-!
# Walks with explicit kernel labels

Two terminal quotients retain the last sign choices as distinct kernels.
The transition in this graph uses only the current Weierstrass equation
and a nonzero root. In particular it has no access to the sign convention.
-/

@[expose] public section

namespace ThetaCGL

open CGL (Curve Valid)

variable {F : Type} [Field F]

/-- A nonbacktracking walk in rooted equations. Zero is excluded because
it generates the dual kernel of the previous step. -/
def Legal (E : Curve F) : List F → Prop
  | [] => True
  | r :: rs => r ≠ 0 ∧ r ^ 2 + E.a * r + E.b = 0 ∧ Legal (move E r) rs

/-- Evaluate the list of specified quotient kernels. -/
def follow (E : Curve F) (rs : List F) : Curve F := rs.foldl move E

/-- Terminal vertex including the two deterministic quotients. -/
def terminal (z : F) : F := (move (legendre 1 (z ^ 4)) 1).digest

/-- Reconstruct the successive kernel coordinates from the public evaluation.
The last two kernels are already fixed by the normalized terminal point
and the current scale. -/
def kernels (sqrt : F → F) (t : Point F) (s : F) : List Bool → List F
  | [] => [s, s * factor t]
  | b :: bs => s :: kernels sqrt (step sqrt t b) (s * factor t) bs

variable {sqrt : F → F} {s : F} {t : Point F}

theorem length (sqrt : F → F) (t : Point F) (s : F) (m : List Bool) :
    (kernels sqrt t s m).length = m.length + 2 := by
  induction m generalizing t s with
  | nil => rfl
  | cons b bs ih => rw [kernels, List.length_cons, ih, List.length_cons]

private theorem second (sqrt : F → F) (t : Point F) (s : F) (m : List Bool) :
    (kernels sqrt t s m)[1]? = some (s * factor t) := by
  cases m with
  | nil => rfl
  | cons b bs => cases bs <;> rfl

variable [Fintype F] [DecidableEq F]

theorem Legal.valid {E : Curve F} {rs : List F} (h : Legal E rs)
    (odd : ringChar F ≠ 2) (v : Valid E) : Valid (follow E rs) := by
  induction rs generalizing E with
  | nil => exact v
  | cons r rs ih => exact ih h.2.2 (valid_move odd v h.2.1)

namespace Parameters

variable (P : Parameters sqrt)
include P

theorem legal (ok : State t s) (m : List Bool) :
    Legal (legendre s (lambda t)) (kernels sqrt t s m) := by
  induction m generalizing t s with
  | nil =>
    rw [kernels, Legal, ok.1.quotient]
    exact ⟨ok.2.1, (legendre_roots _ _).value, mul_ne_zero ok.2.1 (ok.1.scale P.nonzero),
      (legendre_roots _ _).value, trivial⟩
  | cons b bs ih =>
    rw [kernels, Legal, P.quotient ok b]
    exact ⟨ok.2.1, (legendre_roots _ _).value, ih (P.next ok b)⟩

theorem endpoint (ok : State t s) (m : List Bool) :
    (follow (legendre s (lambda t)) (kernels sqrt t s m)).digest =
      terminal (hash sqrt t m) := by
  induction m generalizing t s with
  | nil =>
    rw [kernels]
    change (move (move (legendre s (lambda t)) s) (s * factor t)).digest =
      terminal (normalize t)
    rw [ok.1.quotient]
    exact scale_digest (mul_ne_zero ok.2.1 (ok.1.scale P.nonzero)) _
  | cons b bs ih =>
    rw [kernels]
    change (follow (move (legendre s (lambda t)) s)
      (kernels sqrt (step sqrt t b) (s * factor t) bs)).digest = _
    rw [P.quotient ok b]
    exact ih (P.next ok b)

theorem injective (ok : State t s) : Function.Injective (kernels sqrt t s) := by
  intro x
  induction x generalizing t s with
  | nil =>
    intro y h
    have he := congrArg List.length h
    simp only [length, List.length_nil, Nat.add_right_cancel_iff] at he
    exact (List.length_eq_zero_iff.mp he.symm).symm
  | cons b bs ih =>
    intro y h
    cases y with
    | nil =>
      have he := congrArg List.length h
      simp [length] at he
    | cons c cs =>
      rw [kernels, kernels, List.cons.injEq] at h
      have e := congrArg (fun rs : List F => rs[1]?) h.2
      simp only [second, Option.some.injEq] at e
      have he := mul_left_cancel₀ (P.next ok b).2.1 e
      obtain rfl := ok.1.sign P.nonzero (P.square ok) he
      rw [ih (P.next ok b) h.2]

end Parameters
end ThetaCGL
