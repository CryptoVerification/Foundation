module

public import Foundation.Hash.Native.IdealWholeExecutionAdaptive

/-!
# Resource bounds on prefixes of ideal executions

All supported prefixes of a uniform two-window invocation. The idle
table remains allocated on the direct branch and is charged separately.
The opaque capability's own payload is excluded from the service cells.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}
namespace Dual

def held (join : Nat → Nat → Nat) : Option Stack.Rows → Nat
  | none => 0
  | some table => Stack.measureRows join table

def extent : Runtime State → Nat
  | .dispatch initial terminal table _ trace raw =>
      max initial.length (max terminal.length (max (Stack.measureRows max table)
        (max (ControllerExtent.traceExtent trace) raw.length)))
  | .active saved body => max (held max saved) (Stack.extent body)

def cells : Runtime State → Nat
  | .dispatch initial terminal table _ trace raw =>
      1 + initial.length + terminal.length + Stack.measureRows (· + ·) table +
        SourceStorage.traceCells trace + 2 * trace.length + raw.length
  | .active saved body => 1 + held (· + ·) saved + Stack.cells body

theorem cells_bound (runtime : Runtime State) (b : Nat) (h : extent runtime ≤ b) :
    cells runtime ≤ 2048 * (b + 1) * (b + 1) := by
  cases runtime with
  | dispatch initial terminal table state trace raw =>
      simp only [extent, max_le_iff] at h
      have ht := (ControllerExtent.trace_length trace).trans h.2.2.2.1
      have hs := (ControllerExtent.trace_cells_cap trace b h.2.2.2.1).trans
        (Nat.mul_le_mul_left _ ht)
      have hr := Stack.rows_cells table b h.2.2.1
      rw [cells]
      nlinarith
  | active saved body =>
      rw [extent, max_le_iff] at h
      have hb := Stack.cells_bound body b h.2
      have hh : held (· + ·) saved ≤ 4 * (b * b) + b := by
        cases saved with
        | none => exact Nat.zero_le _
        | some table => exact Stack.rows_cells table b h.1
      rw [cells]
      nlinarith

theorem tick_growth (ideal : Ideal n κ State) (before after : Runtime State)
    (h : after ∈ (tick (bitOracle ideal) before).support) :
    extent after ≤ extent before + (n + 5) := by
  cases before with
  | active saved body =>
      rw [tick, PMF.mem_support_map_iff] at h
      obtain ⟨next, hn, rfl⟩ := h
      have hg := Stack.tick_growth ideal body next hn
      simp only [extent, max_le_iff]
      omega
  | dispatch initial terminal table state trace raw =>
      cases raw
      case' cons bit rest => cases bit
      all_goals
        rw [tick, PMF.mem_support_pure_iff] at h
        subst after
        simp only [extent, held, Stack.extent, Stack.begin, Stack.Command.measure,
          Stack.Context.measure, Stack.RawKey.measure, scratch, Stack.measureRows,
          List.length_nil, List.length_cons, max_le_iff]
        omega

def capacity (n κ count length prior : Nat) :=
  n + κ + count + length + prior + 1 + budget n κ count length * (n + 5)

def peak (n κ count length prior : Nat) :=
  2048 * (capacity n κ count length prior + 1) * (capacity n κ count length prior + 1)

theorem peak_bound (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
    (table : Table n κ) (state : State) (prior : History) (raw : List Bool)
    (elapsed : Nat) (within : elapsed ≤ budget n κ table.length raw.length)
    (runtime : Runtime State)
    (hs : runtime ∈ (TimedExecution.eval (tick (bitOracle ideal)) elapsed
      (.dispatch initial.toList terminal.toList (Stack.rows table) state prior raw)).support) :
    cells runtime ≤ peak n κ table.length raw.length (ControllerExtent.traceExtent prior) := by
  refine cells_bound runtime _ ?_
  have h := ResourceGrowth.prefix_bound (tick (bitOracle ideal)) extent (n + 5)
    (tick_growth ideal) _ elapsed within _ runtime hs
  refine h.trans (Nat.add_le_add_right ?_ _)
  have hr := Stack.rows_extent table
  simp only [extent, Bits.length_toList, max_le_iff]
  omega

theorem budget_mono {n κ m l n' κ' m' l' : Nat}
    (hn : n ≤ n') (hk : κ ≤ κ') (hm : m ≤ m') (hl : l ≤ l') :
    budget n κ m l ≤ budget n' κ' m' l' := by
  have ht := uniformTime_mono hn hk hm
  unfold budget transferTime localTime insertionTime
  gcongr

theorem peak_mono {n κ m l p n' κ' m' l' p' : Nat}
    (hn : n ≤ n') (hk : κ ≤ κ') (hm : m ≤ m') (hl : l ≤ l') (hp : p ≤ p') :
    peak n κ m l p ≤ peak n' κ' m' l' p' := by
  have ht := budget_mono hn hk hm hl
  unfold peak capacity
  gcongr

theorem budget_polynomial {n κ m l : Nat → Nat} (hn : PolynomiallyBounded n)
    (hk : PolynomiallyBounded κ) (hm : PolynomiallyBounded m) (hl : PolynomiallyBounded l) :
    PolynomiallyBounded (fun i => budget (n i) (κ i) (m i) (l i)) := by
  have h1 := PolynomiallyBounded.const 1
  have h2 := PolynomiallyBounded.const 2
  have h3 := PolynomiallyBounded.const 3
  have hv := (hn.add h1).add (h1.add (hn.add h1))
  have hc := ((h2.mul hl).add h2).add ((((h2.mul hl).add (h3.mul hn)).add
    (PolynomiallyBounded.const 7)).add (hv.add h1))
  exact ((uniformTime_polynomial hn hk hm).add hc).add h1

theorem peak_polynomial {n κ m l p : Nat → Nat} (hn : PolynomiallyBounded n)
    (hk : PolynomiallyBounded κ) (hm : PolynomiallyBounded m) (hl : PolynomiallyBounded l)
    (hp : PolynomiallyBounded p) :
    PolynomiallyBounded (fun i => peak (n i) (κ i) (m i) (l i) (p i)) := by
  have h1 := PolynomiallyBounded.const 1
  have hc := ((((((hn.add hk).add hm).add hl).add hp).add h1).add
    ((budget_polynomial hn hk hm hl).mul (hn.add (PolynomiallyBounded.const 5)))).add h1
  exact ((PolynomiallyBounded.const 2048).mul hc).mul hc

end Dual
end Foundation.Hash.Native.SimulatorUniform
