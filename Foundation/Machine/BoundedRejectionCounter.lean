module

public import Foundation.Machine.BoundedRejectionSampling

/-!
# The counter invariant for bounded rejection sampling

Time and tape invariants for the actual unary counter.
-/

@[expose] public section

namespace Machine.BoundedRejectionSampling
set_option maxRecDepth 6000

theorem blanks_bits (k : Nat) : (blanks k).bits = [] := by
  simp [blanks, Tape.bits]

private def search (s r : Nat) (c : Option Bool) (right : List (Option Bool))
    (old : Nat) : Configuration :=
  { pc := 12
    inputTape := { left := marks s ++ tokens r, current := c, right := right }
    outputTape := blanks old }

private def found (r : Nat) (right : List (Option Bool)) (old : Nat) : Configuration :=
  match r with
  | 0 => { pc := 48, inputTape := { right := right }, outputTape := blanks old }
  | k + 1 =>
    { pc := 14, inputTape := { left := tokens k, current := some true, right := right },
      outputTape := blanks old }

private theorem skip (s r : Nat) (c : Option Bool) (right : List (Option Bool)) (old : Nat) :
    evalConfigWithin program (search s r c right old) (2 * s + 2) =
      PMF.pure (found r (marks s ++ c :: right) old) := by
  induction s generalizing c right with
  | zero => apply checked; cases r <;> rfl
  | succ s ih =>
    have h : trace 2 (search (s + 1) r c right old) =
        some (search s r (some false) (c::right) old) := rfl
    rw [show 2 * (s + 1) + 2 = 2 + (2 * s + 2) by omega, evalConfigWithin_add, checked h,
      PMF.pure_bind, ih]
    simp only [marks, List.replicate_succ', List.append_assoc, List.singleton_append]

private def back (left r right : Nat) (bits : List Bool) (old : Nat) : Configuration :=
  { pc := 15
    inputTape :=
      { left := marks left ++ tokens r, current := some false, right :=
        marks right ++ none :: suffix bits }
    outputTape := blanks old }

/-- The newly spent token remains in the left prefix. -/
def ready (s r : Nat) (bits : List Bool) (old : Nat) : Configuration :=
  { counter s r bits old with pc := 17 }

private theorem return_separator (left r right : Nat) (bits : List Bool) (old : Nat) :
    evalConfigWithin program (back left r right bits old) (2 * right + 2) =
      PMF.pure (ready (left + right + 1) r bits old) := by
  induction right generalizing left with
  | zero => apply checked; rfl
  | succ right ih =>
    have h : trace 2 (back left r (right + 1) bits old) =
        some (back (left + 1) r right bits old) := rfl
    rw [show 2 * (right + 1) + 2 = 2 + (2 * right + 2) by omega, evalConfigWithin_add, checked h,
      PMF.pure_bind, ih, show left + 1 + right = left + (right + 1) by omega]

/-- Exactly one token becomes a zero before a fresh attempt starts. -/
theorem consume (s r : Nat) (bits : List Bool) (old : Nat) :
    evalConfigWithin program (counter s (r + 1) bits old) (4 * s + 5) =
      PMF.pure (ready (s + 1) r bits old) := by
  have h : trace 1 (found (r + 1) (marks s ++ none :: suffix bits) old) =
      some (back 0 r s bits old) := rfl
  change evalConfigWithin program (search s (r + 1) none (suffix bits) old) _ = _
  rw [show 4 * s + 5 = (2 * s + 2) + (1 + (2 * s + 2)) by omega, evalConfigWithin_add,
    skip, PMF.pure_bind,
    evalConfigWithin_add, checked h, PMF.pure_bind, return_separator, Nat.zero_add]

/-- The missing token physically reaches the halt instruction, including
when every requested draw was rejected. -/
theorem exhausted (s : Nat) (bits : List Bool) (old k : Nat) :
    run (counter s 0 bits old) (2 * s + 3 + k) = PMF.pure (some []) := by
  let c := found 0 (marks s ++ none :: suffix bits) old
  have h : trace 1 c = some { c with halted := true } := rfl
  change run (search s 0 none (suffix bits) old) _ = _
  rw [show 2 * s + 3 + k = (2 * s + 2) + (1 + k) by omega, run_add, skip, PMF.pure_bind,
    run_trace h, run_halted _ rfl]
  exact congrArg (fun bs => PMF.pure (some bs)) (blanks_bits old)

theorem one (r k : Nat) :
    run (counter 0 (r + 1) [true] 0) (10 + k) = PMF.pure (some [false]) := by
  have h : trace 5 (ready 1 r [true] 0) =
      some ({ pc := 23
              halted := true
              inputTape := { left := some true :: none :: some false :: tokens r }
              outputTape := { current := some false } } : Configuration) := rfl
  rw [show 10 + k = (4 * 0 + 5) + (5 + k) by omega, run_add, consume, PMF.pure_bind,
    run_trace h, run_halted _ rfl]
  rfl

end Machine.BoundedRejectionSampling
