module

public import Foundation.Hash.Native.IdealWholeExecutionLink

/-!
# Interleaved queries in native and ideal executions

Two interleaving examples. The first checks a response-dependent branch
and a repeated key against a nonconstant capability. The second starts at a
concrete interactive image and exercises both windows of the ideal service.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Dual.Examples

def z : Bits 1 := fun _ => false
def o : Bits 1 := fun _ => true

noncomputable def count : Ideal 1 1 Nat := fun state _ =>
  PMF.pure (state + 1, if state = 1 then o else z)

def key : Key 1 1 := (z, true, o)

def dialogue : CryptoOracle.Program (Request 1 1) (List Bool) (List (List Bool)) :=
  .query (.inl [z]) fun first =>
    if first = z.toList then
      .query (.inr key) fun second =>
        .query (.inr key) fun third =>
          .query (.inl []) fun fourth => .done [first, second, third, fourth]
    else .done []

def events (prior : History) : History :=
  (hashRequest ([] : List (Bits 1)), z.toList) ::
    (hashRequest ([] : List (Bits 1)), o.toList) :: (hashRequest [z], z.toList) :: prior

theorem four_rounds (prior : History) :
    dialogue.run (physical z o count) (store (⟨[], 0, prior⟩ : Journal 1 1 Nat)) =
      PMF.pure ⟨[z.toList, o.toList, o.toList, z.toList],
        ⟨Stack.rows [(key, o)], 3, events prior⟩,
        [(.inl [z], z.toList), (.inr key, o.toList), (.inr key, o.toList),
            (.inl [], z.toList)]⟩ := by
  rw [adaptive_joint]
  simp [dialogue, Program.run, journal, worldLaw, count, directReply, logReply, key, compressionLaw,
    compressionSimulator_eq, messagePrefix, replyFor, callsFor, terminalMessage, PMF.pure_map,
    Program.mapState, store, events, encodePair]

namespace Concrete

open CryptoOracle.Interactive.ServiceCompiler

def empty : Bits 0 := fun _ => false

def commands (bits : List Bool) : Code :=
  bits.reverse.flatMap (fun b => [.native (.moveLeft .output),
      .native (.write .output b)]) ++ [.call]

def caller : Code :=
  commands [false, false, false] ++ commands [false, true, true, false] ++
    commands [false, true, true, false] ++ commands [true]

def request : Request 0 0 := .inr (empty, true, empty)
def program : CryptoOracle.Program (Request 0 0) (Bits 0) Unit :=
  .query (.inl []) fun _ => .query request fun _ => .query request fun _ => .done ()

def wire := codec 0 0 (fun _ : Unit => [])

/-- There is only one possible zero-width response. Sum the encoded
frame lengths along this concrete caller, including all transfer phases. -/
def measured : Nat → Frame → Nat
  | 0, _ => 0
  | t + 1, c => localSize c + match transition caller c with
    | .deterministic d => measured t d
    | .oracleCall m (false :: raw) => measured t (resume c m raw [])
    | _ => 0

private def Fits (fuel : Nat) (c : Frame) (p : CryptoOracle.Program (Request 0 0) (Bits 0) Unit) :=
  ∀ room, measured fuel c ≤ room → Implements wire caller room fuel c p

variable {c d : Frame} {p : CryptoOracle.Program (Request 0 0) (Bits 0) Unit} {t : Nat}

private theorem move (eq : transition caller c = .deterministic d) (tail : Fits t d p) :
    Fits (t + 1) c p := by
  intro room h
  rw [measured, eq] at h
  exact .localStep ((Nat.le_add_right _ _).trans h) eq (tail room ((Nat.le_add_left _ _).trans h))

private theorem invoke {m : Machine.Configuration} {q : Request 0 0}
    (eq : transition caller c = .oracleCall m (false :: packet q))
    (tail : Fits t (resume c m (packet q) []) p) :
    Fits (t + 1) c (.query q fun _ => p) := by
  intro room h
  rw [measured, eq] at h
  refine .query ((Nat.le_add_right _ _).trans h) eq ?_
  intro r
  have he : wire.response r = [] := List.length_eq_zero_iff.mp (Bits.length_toList r)
  rw [he]
  exact tail room ((Nat.le_add_left _ _).trans h)

private theorem finish {m : Machine.Configuration}
    (eq : transition caller c = .oracleCall m [true]) :
    Fits (t + 1) c (.done ()) := by
  intro room h
  rw [measured] at h
  exact .submit ((Nat.le_add_right _ _).trans h) eq

def room := measured 72 (.initial () [])

theorem implements : Implements wire caller room 72 (.initial () []) program := by
  suffices h : Fits 72 (.initial () []) program from h room le_rfl
  iterate 15 refine move rfl ?_
  refine invoke rfl ?_
  iterate 21 refine move rfl ?_
  refine invoke rfl ?_
  iterate 21 refine move rfl ?_
  refine invoke rfl ?_
  iterate 9 refine move rfl ?_
  exact finish rfl

noncomputable def external : Ideal 0 0 Nat := fun state _ => PMF.pure (state + 1, empty)

def report : Observation (Table 0 0 × Nat) (List (Bits 0)) (Bits 0) :=
  ⟨[], ([((empty, true, empty), empty)], 2),
    [((packet (.inl [] : Request 0 0), []), [([], empty)]),
      ((packet request, []), [([], empty)]),
      ((packet request, []), [])]⟩

theorem linked_trace :
    (linked empty empty external caller [] 72 ([], 0)).map read = PMF.pure (some report) := by
  rw [linked_joint empty empty external implements]
  simp [program, reference, interface, request, worldLaw, compressionLaw, compressionSimulator_eq,
    external, directReply, messagePrefix, replyFor, callsFor, terminalMessage, PMF.pure_map,
    codec, exchange, Codec.packet, Observation.push, report]
  rw [show empty.toList = [] from List.length_eq_zero_iff.mp (Bits.length_toList empty)]

theorem linked_bounds (out : Option (Finish (Table 0 0 × Nat) (List (Bits 0)) (Bits 0)))
    (h : out ∈ (linked empty empty external caller [] 72 ([], 0)).support) :
    ∃ f, out = some f ∧ Within (limits 0 0 72 room) room 72 f :=
  linked_resources empty empty external implements ([], 0) out h

end Concrete
end Dual.Examples
end Foundation.Hash.Native.SimulatorUniform
