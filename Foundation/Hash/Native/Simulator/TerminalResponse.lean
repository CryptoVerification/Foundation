module

public import Foundation.Hash.Native.Simulator.IdealTransfer

/-!
# Response laws for terminal reconstruction

Exact joint laws for the paths from a failed reconstruction or a
completed hash call to an exported packet. The key is recovered from the
protected tape, the old table is reused in place, and the returned bits
are read from the native insertion program's actual output tape.
-/

@[expose] public section

variable {State : Type*}

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat}

def returned (state : State) (trace : History) (table : Table n κ)
    (value : Bits n) : Control State :=
  .returned (saved state trace table) value.toList

def remember (state : State) (trace : History) (table : Table n κ)
    (query : Key n κ) (value : Bits n) : Control State :=
  returned state trace ((query, value) :: table) value

noncomputable def drawLaw (state : State) (trace : History) (table : Table n κ) (query : Key n κ) :
    PMF (Control State) :=
  (uniform (Bits n)).map (remember state trace table query)

noncomputable def hashLaw (ideal : Ideal n κ State) (state : State) (trace : History)
    (table : Table n κ) (query : Key n κ) (blocks : List (Bits κ)) : PMF (Control State) :=
  (ideal state blocks).map fun answer =>
    remember answer.1 ((hashRequest blocks, answer.2.toList) :: trace) table query answer.2

def finishLimit (n κ : Nat) : Nat := SimulatorFreshResponse.steps n κ + (2 * n + 2 + 1)

def retrieveLimit (n κ count : Nat) : Nat :=
  (3 * n + 2 * κ + 4) * count + 2 * (n + κ + 1) + 2 * count + 6

def recoverLimit (n κ count : Nat) : Nat :=
  retrieveLimit n κ count + (n + 1 + finishLimit n κ + 1)

def requestLimit (κ count : Nat) : Nat := count * (2 * κ + 2) + 1

def callLimit (n κ count : Nat) : Nat :=
  (2 * requestLimit κ count + 2) +
    ((2 * requestLimit κ count + 3 * n + 7) + (recoverLimit n κ count + 1))

theorem retrieve_bound (query : Key n κ) (table : Table n κ) (input : Tape)
    (layout : Stored query table table.length input) :
    input.left.length + 1 + ((compressionPacket query).length + 1) + table.length ≤
      retrieveLimit n κ table.length := by
  obtain ⟨counter, hl, hc⟩ := layout
  have h := congrArg List.length hc
  simp only [SimulatorReconstruct.tapeContent, storage, List.length_append, List.length_cons,
    List.length_reverse, List.length_map, hl, compressionPacket_length,
      SimulatorLookup.tableBits_length] at h
  rw [compressionPacket_length, retrieveLimit]
  omega

variable (initial : Bits n) (terminal : Bits κ) (ideal : Ideal n κ State)
local notation "settles" => Settles (step initial terminal ideal)

/-- Each native segment really runs until its terminal frame. The extra
step is the handoff, whose input is precisely that terminal frame. -/
theorem segment_pure (segment : Segment) {t m : Nat} {start finish : Configuration State}
    {law : PMF (Control State)}
    (run : TimedExecution.eval (Reification.timedStep (image initial terminal segment)
        (bitOracle ideal))
      t start = PMF.pure finish)
    (stop : Reification.terminal finish.control = true)
    (post : settles m (handoff segment finish) law) :
    settles (t + (m + 1)) (.run segment start) law :=
  Settles.native_pure _ _ _ (step_active initial terminal ideal segment) run
    (Settles.one (step_halted initial terminal ideal segment finish stop) post)

theorem segment_map (segment : Segment) {t m : Nat} {start : Configuration State}
    {finish : α → Configuration State} {law : PMF α} (after : α → Control State)
    (run : TimedExecution.eval (Reification.timedStep (image initial terminal segment)
        (bitOracle ideal))
      t start = law.map finish)
    (stop : ∀ a, Reification.terminal (finish a).control = true)
    (post : ∀ a ∈ law.support, settles m (handoff segment (finish a)) (PMF.pure (after a))) :
    settles (t + (m + 1)) (.run segment start) (law.map after) :=
  Settles.native_map _ _ _ (step_active initial terminal ideal segment)
    (next := fun a => PMF.pure (after a)) run (fun a ha =>
      Settles.one (step_halted initial terminal ideal segment (finish a) (stop a)) (post a ha))

variable (state : State) (trace : History) (query : Key n κ) (table : Table n κ)

theorem export_settles (left : List (Option Bool)) (value : Bits n) :
    settles (2 * n + 2) (emitStart state trace (Tape.ofBits (SimulatorLookup.tableBits table))
      (FixedWidthCopy.frontier left (value.toList.map some ++ [none])))
      (PMF.pure (returned state trace table value)) := by
  have h := export_run initial terminal ideal state trace
    (Tape.ofBits (SimulatorLookup.tableBits table))
    left value.toList
  rw [Bits.length_toList] at h
  exact Settles.pre (m := 0) h (Settles.done rfl)

theorem draw_settles :
    settles (finishLimit n κ)
      (.run .draw (NativeCode.frame state trace (SimulatorFresh.start query table [])))
      (drawLaw state trace table query) := by
  exact segment_map initial terminal ideal .draw (remember state trace table query)
    (SimulatorFreshResponse.run (bitOracle ideal) state trace query table []) (fun _ => rfl)
    (fun value _ => export_settles initial terminal ideal state trace
      ((query, value) :: table) _ value)

theorem insert_settles (value : Bits n) :
    settles (finishLimit n κ)
      (.run .insert (NativeCode.frame state trace (SimulatorRemember.start
            (query, value) table [])))
      (PMF.pure (remember state trace table query value)) := by
  have h := segment_pure initial terminal ideal .insert
    (SimulatorRememberResponse.run (bitOracle ideal) state trace (query, value) table []) rfl
    (export_settles initial terminal ideal state trace ((query, value) :: table) _ value)
  exact h.mono (by unfold finishLimit SimulatorFreshResponse.steps; omega)

theorem failed_settles (input : Tape) (layout : Stored query table table.length input) :
    settles (recoverLimit n κ table.length) (.move (.rewind false) state trace input {} [] [])
      (drawLaw state trace table query) := by
  have h := retrieve_run initial terminal ideal state trace false query table input {} layout
  have next : step initial terminal ideal (.move (.skip false) state trace
      { right := (SimulatorLookup.tableBits table).map some }
      { left := (compressionPacket query).reverse.map some ++ [] } [] []) =
      PMF.pure (.run .draw (NativeCode.frame state trace
          (SimulatorFresh.start query table []))) := by
    change PMF.pure (Control.run .draw (NativeCode.frame state trace
      { inputTape := { FixedWidthCopy.frontier [] ((SimulatorLookup.tableBits table).map
            some) with left := [none] },
        outputTape := { left := (compressionPacket query).reverse.map some ++ [] } })) = _
    rw [frontier_ofBits]
    rfl
  have bound := retrieve_bound query table input layout
  exact (Settles.pre h (Settles.one next (draw_settles initial terminal ideal state
        trace query table))).mono
    (by unfold recoverLimit; omega)

theorem recovered_settles (input : Tape) (layout : Stored query table table.length input)
    (value : Bits n) :
    settles (recoverLimit n κ table.length)
      (.move (.rewind true) state trace input (Machine.Tape.ofPacket value.toList) [] [])
      (PMF.pure (remember state trace table query value)) := by
  have h := retrieve_run initial terminal ideal state trace true query table input
    (Machine.Tape.ofPacket value.toList) layout
  have next : step initial terminal ideal (.move (.skip true) state trace
      { right := (SimulatorLookup.tableBits table).map some }
      (FixedWidthCopy.frontier ((compressionPacket query).reverse.map some ++ [])
        (value.toList.map some ++ [none])) [] []) =
      PMF.pure (.move .appendValue state trace (Tape.ofBits (SimulatorLookup.tableBits table))
        (FixedWidthCopy.frontier ((compressionPacket query).reverse.map some)
          (value.toList.map some ++ [none])) [] []) := by
    change PMF.pure (Control.move .appendValue state trace
      (FixedWidthCopy.frontier [] ((SimulatorLookup.tableBits table).map some))
      (FixedWidthCopy.frontier ((compressionPacket query).reverse.map some ++ [])
        (value.toList.map some ++ [none])) [] []) = _
    rw [frontier_ofBits, List.append_nil]
  have append := append_run initial terminal ideal state trace
    (Tape.ofBits (SimulatorLookup.tableBits table))
    ((compressionPacket query).reverse.map some) value.toList
  rw [Bits.length_toList] at append
  have exactStart : SimulatorRemember.start (query, value) table [] =
      { inputTape := Tape.ofBits (SimulatorLookup.tableBits table),
        outputTape := { left := value.toList.reverse.map some ++
            (compressionPacket query).reverse.map some } } := by
    simp [SimulatorRemember.start, List.reverse_append]
  have post := insert_settles initial terminal ideal state trace query table value
  rw [exactStart] at post
  have bound := retrieve_bound query table input layout
  exact (Settles.pre h (Settles.one next (Settles.pre append post))).mono
    (by unfold recoverLimit; omega)

theorem successful_settles (input : Tape) (layout : Stored query table table.length input)
    (blocks : List (Bits κ)) (hblocks : blocks.length ≤ table.length) (left : List (Option Bool)) :
    settles (callLimit n κ table.length)
      (.move (.collect .request) state trace input
        (FixedWidthCopy.frontier left ((hashRequest blocks).map some)) [] [])
      (hashLaw ideal state trace table query blocks) := by
  have ht := transfer_run initial terminal ideal state trace .request input left
    (hashRequest blocks) [] rfl
  rw [List.append_nil] at ht
  have hc := segment_map initial terminal ideal .hash
    (fun answer : State × Bits n =>
      remember answer.1 ((hashRequest blocks, answer.2.toList) :: trace) table query answer.2)
    (hash_run ideal state trace input blocks) (fun _ => rfl)
    (fun answer _ => recovered_settles initial terminal ideal answer.1
      ((hashRequest blocks, answer.2.toList) :: trace) query table input layout answer.2)
  have hlen : (hashRequest blocks).length ≤ requestLimit κ table.length := by
    rw [hashRequest_length, requestLimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hblocks) _
  exact (Settles.pre ht hc).mono (by unfold callLimit; omega)

end Foundation.Hash.Native.SimulatorIdealService
