module

public import Foundation.Hash.Native.Simulator.TerminalLayout

/-!
# Tape layouts at the two exits of the terminal guard

Both guard exits are physical halts. At the match exit a blank precedes
the digest. At the mismatch exit a bit of the nonempty key precedes the flag.
This distinguishes the exits even for zero-width digests and payloads.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}

def guardTail (n κ : Nat) : Code := SimulatorKeyProtect.code n κ [.native .halt]
def guardReject : Code := OutputSeekFlag.code [.native .halt]
def guardProgram (n : Nat) (terminal : Bits κ) : Code :=
  SimulatorTerminalFuel.code terminal n (guardTail n κ) guardReject

private def guardHead (n : Nat) (terminal : Bits κ) : Code :=
  CodeRelocation.host
    (SimulatorTerminalFuel.guardPrefix terminal (SimulatorTerminalFuel.body n κ (guardTail n κ)))
    (SimulatorTerminalFuel.body n κ [])

private theorem guardProgram_host (n : Nat) (terminal : Bits κ) :
    guardProgram n terminal = CodeRelocation.host (guardHead n terminal)
      (CodeRelocation.host (guardTail n κ) guardReject) := by
  rw [guardProgram, SimulatorTerminalFuel.code, SimulatorTerminalFuel.guard_host,
    SimulatorTerminalFuel.body_link, CodeRelocation.host_assoc, ← CodeRelocation.host_assoc,
    ← SimulatorTerminalFuel.body_link]
  rfl

theorem guardProgram_length (n : Nat) (terminal : Bits κ) :
    (guardProgram n terminal).length = 14 * n + 15 * κ + 68 := by
  rw [guardProgram, SimulatorTerminalFuel.code_length, guardTail, SimulatorKeyProtect.code_length]
  have h : guardReject.length = 5 := rfl
  rw [h]
  simp only [List.length_cons, List.length_nil]
  omega

theorem native_halt (oracle : BitOracle State) (state : State) (trace : History)
    (source : Code) (machine : Machine.Configuration) (ha : machine.halted = false)
    (hop : source[machine.pc]? = some (.native .halt)) :
    TimedExecution.eval (Reification.timedStep source oracle) 1
      (NativeCode.frame state trace machine) =
      PMF.pure (NativeCode.frame state trace { machine with halted := true }) := by
  simp [TimedExecution.eval, Reification.timedStep, Reification.terminal, NativeCode.frame, ha,
    Reification.perform, Reification.action, transition, hop, Machine.Instruction.next]

def guardTime (table : Table n κ) : Nat :=
  SimulatorTerminalFuel.steps table + (11 * n + 12 * κ + 6 * table.length + 26) + 1

theorem guard_accept (oracle : BitOracle State) (state : State) (trace : History)
    (target : Bits n) (terminal : Bits κ) (table : Table n κ) :
    ∃ pc, TimedExecution.eval (Reification.timedStep (guardProgram n terminal) oracle)
      (guardTime table)
        (NativeCode.frame state trace (SimulatorTerminalFuel.flagStart target terminal table)) =
      PMF.pure (NativeCode.frame state trace
        { SimulatorKeyProtect.finish table table.length (target, (true, terminal)) with
          pc := pc, halted := true }) := by
  let query : Key n κ := (target, (true, terminal))
  let tail := CodeRelocation.host [.native .halt] guardReject
  have hp : TimedExecution.eval (Reification.timedStep (guardProgram n terminal) oracle)
      (SimulatorTerminalFuel.steps table)
      (NativeCode.frame state trace (SimulatorTerminalFuel.flagStart target terminal table)) =
      PMF.pure (CodeRelocation.frame (guardHead n terminal).length
        (NativeCode.frame state trace (SimulatorKeyProtect.start table table.length query))) := by
    simpa only [guardProgram, SimulatorTerminalFuel.steps, guardHead, CodeRelocation.code_length,
      SimulatorKeyProtect.start, SimulatorFuelPrepare.finish,
        SimulatorTerminalFuel.queryCells, query]
      using SimulatorTerminalFuel.accepted_run oracle state trace
        (guardTail n κ) guardReject target terminal table
  have htail : CodeRelocation.host (guardTail n κ) guardReject =
    SimulatorKeyProtect.code n κ tail := by
    rw [guardTail, SimulatorKeyProtect.link, CodeRelocation.host_assoc]
    exact (SimulatorKeyProtect.link n κ tail).symm
  have hk := SimulatorKeyProtect.run oracle state trace tail table.length query table
  have hh := native_halt oracle state trace tail
    (SimulatorKeyProtect.finish table table.length query) rfl rfl
  rw [guardTime, Nat.add_assoc, TimedExecution.eval_add, hp, PMF.pure_bind, guardProgram_host,
    CodeRelocation.eval, htail, TimedExecution.eval_add, hk, PMF.pure_bind,
      SimulatorKeyProtect.link,
    CodeRelocation.eval, hh, PMF.pure_map, PMF.pure_map]
  exact ⟨_, rfl⟩

theorem guard_reject (oracle : BitOracle State) (state : State) (trace : History)
    (query : Key n κ) (terminal : Bits κ) (table : Table n κ)
    (h : ¬ (query.2.1 = true ∧ query.2.2 = terminal)) :
    ∃ time pc, time ≤ 5 * κ + 11 ∧
      TimedExecution.eval (Reification.timedStep (guardProgram n terminal) oracle) time
          (NativeCode.frame state trace (SimulatorFresh.startAtFlag query table [])) =
        PMF.pure (NativeCode.frame state trace
          { SimulatorFresh.startAtFlag query table [] with pc := pc, halted := true }) := by
  let accepted := SimulatorTerminalFuel.body n κ (guardTail n κ)
  obtain ⟨k, hk, hg⟩ := SimulatorTerminalGuard.rejected_recovered oracle state trace terminal
    accepted [.native .halt] ({ Tape.ofBits (SimulatorLookup.tableBits table) with left :=
        [none] } : Tape)
    false query [] h
  let start := SimulatorFresh.startAtFlag query table []
  change TimedExecution.eval (Reification.timedStep (guardProgram n terminal) oracle) _
    (NativeCode.frame state trace start) =
    PMF.pure (CodeRelocation.frame (SimulatorTerminalGuard.rejectedPrefix terminal accepted).length
      (CodeRelocation.frame OutputSeekFlag.scanPrefix.length
          (NativeCode.frame state trace start))) at hg
  refine ⟨SimulatorNonterminalFresh.guardSteps k + 1,
    (SimulatorTerminalGuard.rejectedPrefix terminal accepted).length +
      OutputSeekFlag.scanPrefix.length, ?_, ?_⟩
  · have hb := SimulatorNonterminalFresh.guardSteps_bound k hk
    omega
  rw [SimulatorNonterminalFresh.guardSteps, TimedExecution.eval_add, hg,
    PMF.pure_bind, guardProgram,
    SimulatorTerminalFuel.code, guardReject, SimulatorTerminalGuard.code_rejected_host,
    CodeRelocation.eval, OutputSeekFlag.code, CodeRelocation.eval,
    native_halt oracle state trace _ start rfl rfl, PMF.pure_map, PMF.pure_map]
  rfl

end Foundation.Hash.Native.SimulatorIdealService
