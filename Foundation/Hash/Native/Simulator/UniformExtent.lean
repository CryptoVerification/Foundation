module

public import Foundation.Crypto.Semantics.ResourceGrowth
public import Foundation.Hash.Native.Simulator.Uniform

/-!
# Local growth of the uniform simulator

Local growth of the fixed register machine. The same traversal of
all fields measures extent with `max` and total occupied cells with `+`.
Each cursor is charged for its entire retained suffix.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Stack
open NativePacketComponent.Resources

variable (join : Nat → Nat → Nat)

def RawKey.measure (key : RawKey) :=
  join key.target.length (join 1 key.block.length)

def Row.measure (row : Row) :=
  join (row.key.measure join) row.value.length

def measureRows : Rows → Nat
  | [] => 0
  | r :: rs => join (r.measure join) (measureRows rs + 1)

def Context.measure (ctx : Context) :=
  join ctx.initial.length (join ctx.terminal.length (ctx.key.measure join))

def Test.measure : Test → Nat
  | .target ctx row rest =>
      join (ctx.measure join) (join (row.measure join) (measureRows join rest))
  | .block ctx value rest =>
      join (ctx.measure join) (join value.length (measureRows join rest))
  | .terminal ctx => ctx.measure join
  | .initial ctx current fuel message =>
      join (ctx.measure join) (join current.length (join (measureRows join fuel) message.length))
  | .previous ctx current fuel message key rest =>
      join (ctx.measure join) (join current.length (join (measureRows join fuel)
        (join message.length (join (key.measure join) (measureRows join rest)))))

def Command.measure : Command → Nat
  | .digest initial terminal pending iv target =>
      join initial.length (join terminal.length (join pending.length
          (join iv.length target.length)))
  | .payload terminal pending iv target _ suffix block =>
      join terminal.length (join pending.length (join iv.length
        (join target.length (join 1 (join suffix.length block.length)))))
  | .lookup ctx cursor => join (ctx.measure join) (measureRows join cursor)
  | .compare test left right _ =>
      join (test.measure join) (join left.length (join right.length 1))
  | .search ctx target fuel message cursor =>
      join (ctx.measure join) (join target.length (join (measureRows join fuel)
        (join message.length (measureRows join cursor))))
  | .prepend ctx previous fuel block message =>
      join (ctx.measure join) (join previous.length (join (measureRows join fuel)
        (join block.length message.length)))
  | .prepare ctx pending reversed | .draw ctx pending reversed =>
      join (ctx.measure join) (join pending.length reversed.length)
  | .write ctx pending output | .read ctx output pending =>
      join (ctx.measure join) (join pending.length output.cells)
  | .insert ctx reversed => join (ctx.measure join) reversed.length
  | .emit reversed output => join reversed.length output.length
  | .done output => output.length

def extent : Runtime State → Nat
  | .work _ trace table cmd =>
      max (ControllerExtent.traceExtent trace) (max (measureRows max table) (cmd.measure max))
  | .call table ctx frame =>
      max (frameSize (fun _ => 0) frame) (max (measureRows max table) (ctx.measure max))

private theorem compared_extent (table : Rows) (test : Test) (equal : Bool) (b : Nat)
    (ht : measureRows max table ≤ b) (hk : test.measure max ≤ b) :
    (compared table test equal).measure max ≤ b + 1 := by
  cases test <;> cases equal <;> simp only [compared, Bool.false_eq_true, ↓reduceIte]
  all_goals try split
  all_goals
    simp only [checkInitial, Command.measure, Test.measure, Context.measure, Row.measure,
      RawKey.measure, measureRows, List.length_nil, List.length_cons, max_le_iff] at hk ⊢
    omega

private theorem pop_cells (t : Tape) : (pop t).cells ≤ t.cells := by
  simp only [pop, FixedWidthCopy.frontier, Tape.ofCells, Tape.cells, List.length_tail]
  omega

private theorem push_cells (bit : Bool) (t : Tape) : (push bit t).cells = t.cells + 1 := by
  simp [push, Tape.cells, Nat.add_assoc]

private theorem call_extent (ideal : Ideal n κ State)
    (table : Rows) (ctx : Context) (frame : Configuration State) (b : Nat)
    (hb : extent (.call table ctx frame) ≤ b)
    (next : Runtime State) (hs : next ∈ (tick (bitOracle ideal) (.call table ctx frame)).support) :
    extent next ≤ b + (n + 5) := by
  rw [tick] at hs
  split at hs
  · cases hc : frame.control <;>
      simp only [hc, PMF.mem_support_pure_iff] at hs <;> subst next <;>
      simp only [extent, Command.measure, frameSize, ControllerExtent.frameExtent,
        ControllerExtent.controlExtent, Machine.ControllerExtent.machine, hc,
        List.length_nil, max_le_iff] at hb ⊢ <;> omega
  · rw [PMF.mem_support_map_iff] at hs
    obtain ⟨frame', hf, rfl⟩ := hs
    have hg := frame_step (fun _ => 0) hashProgram (bitOracle ideal) 0 n
      (fun s q a ha => ⟨le_rfl, SimulatorIdealService.Resources.oracle_response ideal s q a ha⟩)
      frame frame' hf
    have ha : EncodedStorage.addressCap hashProgram = 0 := rfl
    rw [increment, ha] at hg
    simp only [extent, max_le_iff] at hb ⊢
    omega



private theorem work_extent (oracle : BitOracle State) (state : State) (trace : History)
    (table : Rows) (cmd : Command) (b : Nat) (hb : extent (.work state trace table cmd) ≤ b)
    (next : Runtime State) (hs : next ∈ (tick oracle (.work state trace table cmd)).support) :
    extent next ≤ b + 2 := by
  cases cmd
  case' digest initial terminal pending iv target => cases initial <;> cases pending
  case' payload terminal pending iv target marker suffix block =>
    cases pending
    case' cons bit tail => cases bit <;> cases tail
    all_goals cases terminal
  case' lookup ctx cursor => cases cursor
  case' search ctx target fuel message cursor => cases cursor
  case' prepend ctx previous fuel block message => cases block
  case' prepare ctx pending reversed => cases pending
  case' write ctx pending output => cases pending
  case' emit reversed output => cases reversed
  case compare test left right equal =>
      simp only [extent, Command.measure, max_le_iff] at hb
      have ha := compared_extent table test equal b hb.2.1 hb.2.2.1
      have hn := compared_extent table test false b hb.2.1 hb.2.2.1
      simp only [Command.measure] at ha hn
      cases left <;> cases right <;>
        simp only [tick, PMF.mem_support_pure_iff] at hs <;> subst next <;>
        simp only [extent, Command.measure, List.length_cons, max_le_iff] at hb ⊢ <;> omega
  case read ctx output acc =>
      have hp := pop_cells output
      cases hc : output.current <;>
        simp only [tick, hc, PMF.mem_support_pure_iff] at hs <;> subst next <;>
        simp only [extent, Command.measure, List.length_cons, max_le_iff] at hb ⊢ <;> omega
  case draw ctx timer acc =>
      cases timer with
      | nil =>
          simp only [tick, PMF.mem_support_pure_iff] at hs
          subst next
          simp only [extent, Command.measure, max_le_iff] at hb ⊢
          omega
      | cons _ timer =>
          simp only [tick, PMF.mem_support_map_iff] at hs
          obtain ⟨bit, _, rfl⟩ := hs
          simp only [extent, Command.measure, List.length_cons, max_le_iff] at hb ⊢
          omega
  all_goals
        simp only [tick, PMF.mem_support_pure_iff] at hs
        subst next
        simp only [extent, checkInitial, Command.measure, Test.measure, Context.measure,
          Row.measure, RawKey.measure, measureRows, List.length_nil, List.length_cons,
          NativeCode.frame, frameSize, ConfigurationEncoding.pc, ControllerExtent.frameExtent,
          ControllerExtent.controlExtent, Machine.ControllerExtent.machine, push_cells,
          show ({} : Tape).cells = 1 by rfl, max_le_iff] at hb ⊢
        omega

theorem tick_growth (ideal : Ideal n κ State) (before after : Runtime State)
    (h : after ∈ (tick (bitOracle ideal) before).support) :
    extent after ≤ extent before + (n + 5) := by
  cases before with
  | call table ctx frame => exact call_extent ideal table ctx frame _ le_rfl after h
  | work state trace table cmd =>
      exact (work_extent _ state trace table cmd _ le_rfl after h).trans
        (Nat.add_le_add_left (by omega) _)

end Stack
end Foundation.Hash.Native.SimulatorUniform
