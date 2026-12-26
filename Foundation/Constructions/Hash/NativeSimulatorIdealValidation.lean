import Foundation.Constructions.Hash.NativeSimulatorIdealTransfer

/-! Public request format and total validation. The decoder is an external
specification. The executing controller only compares the width and sentinel,
then pushes the bits onto a real output tape. -/
namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open Foundation.Symmetric
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n κ : Nat}

def parseQuery (n κ : Nat) (request : List Bool) : Option (Key n κ) := do
  let target ← (fixedBits n).decode (request.take n)
  let marker :: tail := request.drop n | none
  let block ← (fixedBits κ).decode (tail.take κ)
  let query := (target, (marker, block))
  if rawQuery query = request then some query else none

private theorem decode_target (v : Bits n) : (fixedBits n).decode v.toList = some v :=
  (fixedBits n).decode_encode v

@[simp] theorem parse_rawQuery (query : Key n κ) : parseQuery n κ (rawQuery query) = some query := by
  rcases query with ⟨target, flag, block⟩
  simp [parseQuery, rawQuery, compressionPacket, List.append_assoc, decode_target]

theorem parseQuery_sound {request : List Bool} {query : Key n κ}
    (h : parseQuery n κ request = some query) : rawQuery query = request := by
  unfold parseQuery at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨target, _, h⟩ := h
  cases ht : request.drop n with
  | nil => simp [ht] at h
  | cons marker tail =>
      simp only [ht, Option.bind_eq_some_iff] at h
      obtain ⟨block, _, h⟩ := h
      split at h
      · cases Option.some.inj h
        assumption
      · cases h

theorem packet_of_length (key : List Bool) (hl : key.length = n + κ + 1) :
    ∃ query : Key n κ, compressionPacket query = key := by
  obtain ⟨target, _, ht⟩ := fixedBits_decode_exists n (key.take n) (by rw [List.length_take]; omega)
  have ht' : target.toList = key.take n := ht
  have hd : (key.drop n).length = κ + 1 := by rw [List.length_drop]; omega
  cases h : key.drop n with
  | nil => simp [h] at hd
  | cons flag tail =>
      rw [h, List.length_cons] at hd
      obtain ⟨block, _, hb⟩ := fixedBits_decode_exists κ tail (by omega)
      have hb' : block.toList = tail := hb
      refine ⟨(target, (flag, block)), ?_⟩
      simp only [compressionPacket, ht', hb', ← h, List.take_append_drop]

theorem parseQuery_none_iff (request : List Bool) :
    parseQuery n κ request = none ↔
      ¬ ∃ key : List Bool, key.length = n + κ + 1 ∧ request = key ++ [false] := by
  constructor
  · rintro h ⟨key, hl, rfl⟩
    obtain ⟨query, rfl⟩ := packet_of_length key hl
    rw [← rawQuery, parse_rawQuery] at h
    cases h
  · intro h
    cases hp : parseQuery n κ request with
    | none => rfl
    | some query =>
        exact False.elim (h ⟨compressionPacket query, compressionPacket_length query, (parseQuery_sound hp).symm⟩)

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
local notation "runFor" => TimedExecution.eval (step initial terminal ideal)

private theorem validate_reject (frame : Configuration State) (pending reversed : List Bool)
    (remaining : Nat) (h : ¬ ∃ key : List Bool, key.length = remaining ∧ pending = key ++ [false]) :
    Settles (step initial terminal ideal) (remaining + 1) (.validate frame pending reversed remaining)
      (PMF.pure (.returned frame [])) := by
  induction remaining generalizing pending reversed with
  | zero =>
      have neq : pending ≠ [false] := fun he => h ⟨[], rfl, he⟩
      have first : step initial terminal ideal (.validate frame pending reversed 0) =
          PMF.pure (.returned frame []) := by
        match pending with
        | [] => rfl
        | [false] => exact False.elim (neq rfl)
        | [true] => rfl
        | bit :: _ :: _ => cases bit <;> rfl
      exact Settles.one first (Settles.done rfl)
  | succ remaining ih =>
      cases pending with
      | nil =>
          have first : step initial terminal ideal (.validate frame [] reversed (remaining + 1)) =
              PMF.pure (.returned frame []) := rfl
          exact (Settles.one first (Settles.done rfl)).mono (by omega)
      | cons bit rest =>
          have first : step initial terminal ideal (.validate frame (bit :: rest) reversed (remaining + 1)) =
              PMF.pure (.validate frame rest (bit :: reversed) remaining) := rfl
          apply Settles.one first
          apply ih
          rintro ⟨key, hl, rfl⟩
          exact h ⟨bit :: key, by rw [List.length_cons, hl], rfl⟩

theorem malformed_settles (frame : Configuration State) (request : List Bool)
    (h : parseQuery n κ request = none) :
    Settles (step initial terminal ideal) (n + κ + 1 + 2) (beginRound frame request)
      (PMF.pure (.returned frame [])) :=
  Settles.one rfl (validate_reject initial terminal ideal frame request [] _ ((parseQuery_none_iff _).mp h))

private theorem validate_run (state : State) (trace : History) (table : Table n κ)
    (key reversed : List Bool) :
    runFor (key.length + 1) (.validate (saved state trace table) (key ++ [false]) reversed key.length) =
      PMF.pure (.move (.build .query) state trace (Tape.ofBits (SimulatorLookup.tableBits table))
        (seed .query) (key.reverse ++ reversed) []) := by
  induction key generalizing reversed with
  | nil => simp [TimedExecution.eval, step, validateStep, saved, NativeCode.frame]
  | cons bit rest ih =>
      rw [List.length_cons, TimedExecution.eval]
      change (PMF.pure (Control.validate (saved state trace table) (rest ++ [false])
        (bit :: reversed) rest.length)).bind _ = _
      rw [PMF.pure_bind, ih]
      simp [List.reverse_cons, List.append_assoc]

theorem ofBits_empty_left (bits : List Bool) :
    ({ Tape.ofBits bits with left := [] } : Tape) = Tape.ofBits bits := by cases bits <;> rfl

def validationTime (n κ : Nat) : Nat := 2 * (n + κ + 1) + 3

theorem validated_run (state : State) (trace : History) (table : Table n κ) (query : Key n κ) :
    runFor (validationTime n κ) (beginRound (saved state trace table) (rawQuery query)) =
      PMF.pure (.run .lookup (NativeCode.frame state trace (SimulatorLookup.scanStart table query [] []))) := by
  have hv := validate_run initial terminal ideal state trace table (compressionPacket query) []
  rw [List.append_nil, compressionPacket_length] at hv
  have hb := build_run initial terminal ideal state trace .query (Tape.ofBits (SimulatorLookup.tableBits table))
    (seed .query) (compressionPacket query).reverse
  rw [List.length_reverse, compressionPacket_length, List.reverse_reverse] at hb
  rw [show validationTime n κ = ((n + κ + 1 + 1) + (n + κ + 1 + 1)) + 1 by unfold validationTime; omega,
    TimedExecution.eval, beginRound, step, PMF.pure_bind, rawQuery, eval_add, hv, PMF.pure_bind, hb]
  have h : FixedWidthCopy.frontier [] ((compressionPacket query).map some ++ [some false]) =
      Tape.ofBits (compressionPacket query ++ [false]) := by
    rw [← frontier_ofBits, List.map_append]
    rfl
  simp only [launch, seed, h, SimulatorLookup.scanStart, ofBits_empty_left]

end Foundation.Hash.Native.SimulatorIdealService
