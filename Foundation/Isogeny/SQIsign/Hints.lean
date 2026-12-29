module

public import Foundation.Isogeny.SQIsign.Hints.Correct
public import Foundation.Isogeny.SQIsign.Hints.Example

/-!
# SQIsign v3.0 public torsion-basis hints

`SQIsign.Hints.correct` covers the byte returned by every successful
honest invocation of Algorithms 4.94–4.95. `generate` additionally
derives success from a single suitable counter, which need not be the
first one. The results do not authenticate arbitrary received hints.
-/

@[expose] public section

namespace SQIsign.Hints

open Isogeny Modulus

variable {p : Nat} [Modulus p] {A : K p} {k c e t : Nat}

/-- A zero adjustment request means that both sides use the full input precision. -/
def precision (e t : Nat) : Nat := if t = 0 then e else t

/-- For an honest result, both the typed hint and the one-byte encoding
recover the same triple. The actual point bases agree under lowering. -/
def Agrees (reg : A ^ 2 ≠ 4) (e t : Nat) (U : Triple p) (v : Wire.Hint) : Prop :=
  ∃ V, fromHint A (precision e t) v = some V ∧
    fromBytes A (precision e t) (Wire.hint.write v) = some V ∧
    Compatible reg e (precision e t) U V ∧ (t = 0 → U = V)

theorem Ready.agreement {h : Nat} (H : Ready A k c h) (le : e ≤ k + 1) (lt : t < e) :
    ∃ U v, toHint A e t = some (U, v) ∧ Agrees H.group.regular e t U v := by
  cases e with
  | zero => omega
  | succ j =>
    cases t with
    | zero =>
      obtain ⟨U, v, B, out, direct, bytes, cert⟩ := H.exact (j := j) (by omega)
      refine ⟨U, v, out, U, direct, bytes, ⟨B, B, cert, cert, ?_, ?_⟩, fun _ => rfl⟩
      all_goals simp [lower, SQIsign.Hints.precision]
    | succ i =>
      obtain ⟨U, V, v, out, direct, bytes, cert⟩ :=
        H.reduced (j := j) (i := i) (by omega) (by omega)
      exact ⟨U, v, out, V, direct, bytes, cert, nofun⟩

/-- Correctness of every successful invocation, including the zero-byte fallback. -/
theorem correct (M : Maximal A k c) (nz : A ≠ 0) (le : e ≤ k + 1) (lt : t < e)
    {U : Triple p} {v : Wire.Hint} (out : toHint A e t = some (U, v)) :
    Agrees M.regular e t U v := by
  cases hit : search A with
  | none => simp [toHint, hit] at out
  | some h =>
    have H : Ready A k c h := ⟨M, nz, hit⟩
    obtain ⟨W, w, eq, ok⟩ := H.agreement le lt
    rw [out, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ok

/-- A witness anywhere in the search range suffices for total correctness. -/
theorem generate (M : Maximal A k c) (nz : A ≠ 0) (le : e ≤ k + 1) (lt : t < e)
    (witness : ∃ w, 0 < w ∧ w < p ∧ accepts A w = true) :
    ∃ U v, toHint A e t = some (U, v) ∧ Agrees M.regular e t U v := by
  obtain ⟨_, l, u, ok⟩ := witness
  obtain ⟨h, hit⟩ := found l u ok
  exact Ready.agreement (h := h) ⟨M, nz, hit⟩ le lt

end SQIsign.Hints
