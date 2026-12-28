module

public import Foundation.Hash.Native.Simulator.TerminalLayout
public import Foundation.Oracle.Native.FixedResponse

/-!
# Protecting the input across a terminal hash call

A protected input tape survives native request export, the one actual
capability call, response loading, and the final halt. Only the capability
itself decodes framed lists of blocks. The continuation lemma below permits
the enclosing controller to leave a segment immediately at its first halt,
even when the native theorem provides only a common upper horizon.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}

abbrev Ideal (n κ : Nat) (State : Type*) := CryptoOracle.Oracle (List (Bits κ)) (Bits n) State

def hashRequest (blocks : List (Bits κ)) : List Bool :=
  FiniteBitEncoding.encodeList (fixedBits κ) blocks

theorem hashRequest_length (blocks : List (Bits κ)) :
    (hashRequest blocks).length = blocks.length * (2 * κ + 2) + 1 := by
  induction blocks with
  | nil => simp [hashRequest, FiniteBitEncoding.encodeList]
  | cons b rest ih =>
      unfold hashRequest at *
      simp only [FiniteBitEncoding.encodeList, List.length_cons, List.length_append,
        FiniteBitEncoding.delimit_length, fixedBits_length, ih, Nat.add_mul, Nat.one_mul]
      omega

variable {State : Type*}

/-- The bit-level interface of the ideal capability. A malformed *internal*
packet is rejected without touching its state. The public raw query is
validated independently before the first lookup instruction. -/
noncomputable def bitOracle (ideal : Ideal n κ State) : BitOracle State :=
  fun state request =>
    match (FiniteBitEncoding.list (fixedBits κ)).decode request with
    | some message => (ideal state message).map fun (answer : State × Bits n) =>
      (answer.1, answer.2.toList)
    | none => PMF.pure (state, [])

theorem bitOracle_request (ideal : Ideal n κ State) (state : State) (blocks : List (Bits κ)) :
    bitOracle ideal state (hashRequest blocks) =
      (ideal state blocks).map (fun answer => (answer.1, answer.2.toList)) := by
  unfold bitOracle
  change (match (FiniteBitEncoding.list (fixedBits κ)).decode
    ((FiniteBitEncoding.list (fixedBits κ)).encode blocks) with
    | some message => (ideal state message).map fun (answer : State × Bits n) =>
      (answer.1, answer.2.toList)
    | none => PMF.pure (state, [])) = _
  rw [FiniteBitEncoding.decode_encode]

def hashProgram : Code := [.call, .native .halt]

def hashStart (input : Tape) (request : List Bool) : Machine.Configuration :=
  { inputTape := input, outputTape := Machine.Tape.ofPacket request }

def hashFinish (input : Tape) (trace : History) (request : List Bool)
    (answer : State × Bits n) : Configuration State :=
  NativeCode.frame answer.1 ((request, answer.2.toList) :: trace)
    { pc := 1, inputTape := input, outputTape :=
      Machine.Tape.ofPacket answer.2.toList, halted := true }

theorem hash_run (ideal : Ideal n κ State) (state : State) (trace : History)
    (input : Tape) (blocks : List (Bits κ)) :
    TimedExecution.eval (Reification.timedStep hashProgram (bitOracle ideal))
        (2 * (hashRequest blocks).length + 3 * n + 7)
        (NativeCode.frame state trace (hashStart input (hashRequest blocks))) =
      (ideal state blocks).map (hashFinish input trace (hashRequest blocks)) := by
  have hw : ∀ answer ∈ (bitOracle ideal state (hashRequest blocks)).support,
    answer.2.length = n := by
    intro answer hs
    rw [bitOracle_request, PMF.mem_support_map_iff] at hs
    obtain ⟨answer, _, rfl⟩ := hs
    exact Bits.length_toList _
  have hc := QueryTransfer.fixed_response_call hashProgram (bitOracle ideal)
    (hashStart input (hashRequest blocks)) state trace (hashRequest blocks) [] [] rfl rfl rfl n hw
  rw [bitOracle_request, PMF.map_comp] at hc
  have hh (answer : State × Bits n) :
      Reification.timedStep hashProgram (bitOracle ideal)
        (QueryTransfer.resumed (hashStart input (hashRequest blocks)).advance trace
          (hashRequest blocks) (answer.1, answer.2.toList)) =
        PMF.pure (hashFinish input trace (hashRequest blocks) answer) := by
    simp [Reification.timedStep, Reification.terminal, Reification.perform,
      Reification.action, transition, hashProgram, QueryTransfer.resumed, hashStart, hashFinish,
      NativeCode.frame, Machine.Configuration.advance, Machine.Instruction.next]
  rw [show 2 * (hashRequest blocks).length + 3 * n + 7 =
      (2 * (hashRequest blocks).length + 3 * n + 6) + 1 by omega, eval_add]
  unfold NativeCode.frame
  rw [hc, PMF.bind_map]
  simp only [Function.comp_def, TimedExecution.eval, hh, PMF.pure_bind]
  rfl

/-- A uniform postcondition for all larger analysis horizons. Actual time
is measured by the first ready configuration in the response procedure. -/
def Settles (step : α → PMF α) (limit : Nat) (start : α) (result : PMF α) : Prop :=
  ∀ t, limit ≤ t → TimedExecution.eval step t start = result

namespace Settles
variable {step : α → PMF α} {x y : α} {t m : Nat} {result : PMF α}

theorem mono (h : Settles step t x result) (hle : t ≤ m) : Settles step m x result :=
  fun k hk => h k (hle.trans hk)

theorem done (h : step x = PMF.pure x) : Settles step 0 x (PMF.pure x) :=
  fun k _ => Block.eval_of_absorbing x h k

theorem one (h : step x = PMF.pure y) (post : Settles step t y result) :
    Settles step (t + 1) x result := by
  rintro (_ | k) hk
  · omega
  rw [TimedExecution.eval, h, PMF.pure_bind, post _ (by omega)]

theorem pre (h : TimedExecution.eval step t x = PMF.pure y) (post : Settles step m y result) :
    Settles step (t + m) x result := by
  intro k hk
  rw [show k = t + (k - t) by omega, eval_add, h, PMF.pure_bind, post _ (by omega)]

private theorem simulate (source : β → PMF β) (terminal : β → Bool) (embed : β → α)
    (absorbs : ∀ b, terminal b = true → source b = PMF.pure b)
    (follows : ∀ b, terminal b = false → step (embed b) = (source b).map embed)
    (next : β → PMF α) (t : Nat) (b : β)
    (post : ∀ c ∈ (TimedExecution.eval source t b).support, Settles step m (embed c) (next c)) :
    Settles step (t + m) (embed b) ((TimedExecution.eval source t b).bind next) := by
  induction t generalizing b with
  | zero =>
      simp only [TimedExecution.eval, PMF.pure_bind, Nat.zero_add]
      exact post b (by simp [TimedExecution.eval])
  | succ t ih =>
      cases h : terminal b with
      | true =>
          rw [Block.eval_of_absorbing _ (absorbs b h)] at post ⊢
          rw [PMF.pure_bind]
          exact (post b (by simp)).mono (by omega)
      | false =>
          rintro (_ | k) hk
          · omega
          rw [TimedExecution.eval, follows b h, PMF.bind_map, TimedExecution.eval, PMF.bind_bind]
          apply bind_congr_of_support
          intro c hc
          apply ih c _ k (by omega)
          intro d hd
          apply post d
          rw [TimedExecution.eval, PMF.mem_support_bind_iff]
          exact ⟨c, hc, hd⟩

theorem native_map (program : Code) (oracle : BitOracle State)
    (embed : Configuration State → α)
    (follows : ∀ b, Reification.terminal b.control = false →
      step (embed b) = (Reification.timedStep program oracle b).map embed)
    {start : Configuration State} {law : PMF β} {finish : β → Configuration State}
    {next : β → PMF α}
    (run : TimedExecution.eval (Reification.timedStep program oracle) t start = law.map finish)
    (post : ∀ a ∈ law.support, Settles step m (embed (finish a)) (next a)) :
    Settles step (t + m) (embed start) (law.bind next) := by
  have h := simulate (step := step) (m := m) (Reification.timedStep program oracle)
    (fun b => Reification.terminal b.control) embed
    (fun b hb => by simp [Reification.timedStep, hb]) follows
    (fun c => TimedExecution.eval step m (embed c)) t start (by
      intro c hc
      rw [run, PMF.mem_support_map_iff] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      intro k hk
      exact (post a ha k hk).trans (post a ha m le_rfl).symm)
  rw [run, PMF.bind_map] at h
  refine fun k hk => (h k hk).trans ?_
  exact bind_congr_of_support _ _ _ (fun a ha => post a ha m le_rfl)

theorem native_pure (program : Code) (oracle : BitOracle State)
    (embed : Configuration State → α)
    (follows : ∀ b, Reification.terminal b.control = false →
      step (embed b) = (Reification.timedStep program oracle b).map embed)
    {start finish : Configuration State}
    (run : TimedExecution.eval (Reification.timedStep program oracle) t start = PMF.pure finish)
    (post : Settles step m (embed finish) result) :
    Settles step (t + m) (embed start) result := by
  have h := simulate (step := step) (m := m) (Reification.timedStep program oracle)
    (fun b => Reification.terminal b.control) embed
    (fun b hb => by simp [Reification.timedStep, hb]) follows
    (fun _ => result) t start (by
      intro c hc
      rw [run, PMF.mem_support_pure_iff] at hc
      subst c
      exact post)
  rwa [run, PMF.pure_bind] at h
end Settles

end Foundation.Hash.Native.SimulatorIdealService
