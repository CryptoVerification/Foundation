module

public import Foundation.Hash.Native.IdealWholeExecutionAdaptive
public import Foundation.Oracle.ServiceTransport
public import Foundation.Symmetric.SecretPrefixMAC.Reachability

/-!
# A physical implementation of the secret-prefix MAC link

Direct implementation of the MAC link using physical row cursors.
The output cursor of one invocation is the input cursor of the next.
Only the prover decodes the table, after the complete execution.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole.Physical

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability TimedExecution
open SimulatorUniform (uniformTime uniformSpace)
open SimulatorIdealService (bitOracle rawQuery)
open MergeJoint.Storage (ROM)
set_option maxHeartbeats 1000000

variable {κ n : Nat}
abbrev Memory (κ n : Nat) := SimulatorUniform.Stack.Rows × (ROM κ n × List (Message κ))
abbrev Receipt (κ n : Nat) := Reply (Memory κ n) (Request κ) (Tag n)
abbrev Completed (κ n : Nat) := Finish (Memory κ n) (Request κ) (Tag n)

def store (s : Saved κ n (ROM κ n)) : Memory κ n := (SimulatorUniform.Stack.rows s.1, s.2)

def decode (s : Memory κ n) : Saved κ n (ROM κ n) :=
  (s.1.map (SimulatorUniform.Stack.readRow n κ), s.2)

@[simp] theorem decode_store (s : Saved κ n (ROM κ n)) : decode (store s) = s := by
  simp [store, decode, SimulatorUniform.Stack.rows, List.map_map, Function.comp_def,
    SimulatorUniform.Stack.readRow_rowBits]

def size (s : Memory κ n) := tableSize n κ s.1.length

@[simp] theorem size_store (s : Saved κ n (ROM κ n)) : size (store s) = retained s := by
  simp [store, size, retained, SimulatorUniform.Stack.rows]

/-- The control path saves the actual row list and returns raw bits.
Decoding the transcript only labels the external observer's log. -/
def receive (signed : List (Message κ)) (peak : Nat)
    (out : SimulatorUniform.Stack.Runtime (ROM κ n) × Nat) : Receipt κ n :=
  let (memory, response) := SimulatorUniform.Dual.collect out.1
  let calls := memory.trace.reverse.filterMap (SimulatorUniform.decodePair n κ)
  ⟨(memory.table, memory.state, signed), response, calls.map (fun c =>
      (Sum.inl c.1, c.2)), out.2, peak⟩

/-- The front end only discriminates the routing bits. The direct port's
message decoder belongs to the challenger. The limits in the interpreter
are observation horizons; they are never read by a transition. -/
noncomputable def device (iv ending : Buffer) (key : Key κ) :
    Vector → Handler (Memory κ n) (Request κ) (Tag n)
  | _, s, false :: sign :: raw =>
    let msg := ((fixedBits κ).list.decode raw).getD []
    let request := if sign then Sum.inr msg else Sum.inl msg
    (oracle RandomOracle.oracle key s.2 request).map fun r =>
      ⟨(s.1, r.1), r.2.toList, [(request, r.2)], 1, size s + n + 1⟩
  | .simulate, s, true :: raw =>
    (runToBoundary (SimulatorUniform.Stack.tick (bitOracle RandomOracle.oracle))
      SimulatorUniform.Stack.boundary (uniformTime iv.length ending.length s.1.length)
      (SimulatorUniform.Stack.begin iv ending s.1 s.2.1 [] raw)).map
        (receive s.2.2 (uniformSpace iv.length ending.length s.1.length))
  | _, s, _ => PMF.pure ⟨s, [], [], 0, size s⟩

variable (initial : Bits n) (terminal : Bits κ) (key : Key κ)

private theorem receive_final (s : Saved κ n (ROM κ n))
    (r : SimulatorUniform.Reply n κ (ROM κ n)) (t : Nat) :
    receive s.2.2 (uniformSpace n κ s.1.length)
      (SimulatorUniform.Stack.encodeFinal [] r, t) =
      (lowReply (controller initial terminal) s (r, t)).relabel store := by
  have calls : (r.calls.map SimulatorUniform.encodePair).filterMap
      (SimulatorUniform.decodePair n κ) = r.calls := by
    induction r.calls with
    | nil => rfl
    | cons c cs ih => simp [ih]
  simp only [receive, SimulatorUniform.Stack.encodeFinal, SimulatorUniform.Dual.collect,
    List.append_nil, ← List.map_reverse, List.reverse_reverse, calls]
  rfl

theorem device_step (s : Saved κ n (ROM κ n)) (q : PublicRequest κ n) :
    device initial.toList terminal.toList key .simulate (store s) (queryWire q) =
      (ports (controller initial terminal) RandomOracle.oracle key .simulate s (queryWire q)).map
        (Reply.relabel store) := by
  rcases q with request | q
  · cases request <;>
      simp only [device, queryWire, ports, direct, size_store, PMF.map_comp] <;> rfl
  · have len : (store s).1.length = s.1.length := by
      simp [store, SimulatorUniform.Stack.rows]
    simp only [queryWire, device, Bits.length_toList, len, ports, controller,
      SimulatorUniform.uniformCompressionCosted, PMF.map_comp]
    change (SimulatorUniform.uniformStopped initial terminal RandomOracle.oracle
      s.1 s.2.1 [] (rawQuery q)).map _ = _
    unfold PMF.map
    apply bind_congr_of_support
    intro out hs
    have frame : out.1 ∈ ((SimulatorUniform.uniformStopped initial terminal RandomOracle.oracle
        s.1 s.2.1 [] (rawQuery q)).map Prod.fst).support := by
      rw [PMF.mem_support_map_iff]
      exact ⟨out, hs, rfl⟩
    rw [SimulatorUniform.uniformStopped_eq, PMF.mem_support_map_iff] at frame
    obtain ⟨r, _, eq⟩ := frame
    dsimp only [Function.comp_apply]
    rw [← eq, SimulatorUniform.Stack.observe_final]
    have pair : (SimulatorUniform.Stack.encodeFinal [] r, out.2) = out := Prod.ext eq rfl
    apply congrArg PMF.pure
    exact (congrArg (receive s.2.2 (uniformSpace n κ s.1.length)) pair.symm).trans
      (receive_final initial terminal s r out.2)

noncomputable def runDevice (iv ending : Buffer) (key : Key κ)
    (image : Code) (tape : Buffer) (fuel : Nat) : PMF (Option (Completed κ n)) :=
  run image size (device iv ending key) fuel tape ([], [], [])

variable {code : Code} {space fuel : Nat} {tape : Buffer} {p : PublicAttack κ n}
  (W : Implements (wire κ n) code space fuel (.initial () tape) p)

include W in
theorem run_eq :
    runDevice initial.toList terminal.toList key (link .simulate code) tape fuel =
      (execution (controller initial terminal) RandomOracle.oracle key
        (link .simulate code) tape fuel []).map (Option.map (Finish.relabel store)) := by
  rw [runDevice, execution, run_link, run_link]
  exact W.transport ((controller_correct initial terminal).matches_port key)
    store retained size size_store _ (device_step initial terminal key) ([], [], [])

include W in
theorem decoded_run :
    (runDevice initial.toList terminal.toList key (link .simulate code) tape fuel).map
      (Option.map (Finish.relabel decode)) =
      execution (controller initial terminal) RandomOracle.oracle key
        (link .simulate code) tape fuel [] := by
  rw [run_eq initial terminal key W, PMF.map_comp]
  have inverse : (Option.map (Finish.relabel (U := Request κ) (V :=
        Tag n) (decode (κ := κ) (n := n))) ∘
      Option.map (Finish.relabel store)) = id := by
    funext f
    cases f with
    | none => rfl
    | some f => simp [Finish.relabel]
  rw [inverse, PMF.map_id]

/-- Observe the result once, after the caller has submitted its answer.
The verifier consumes the same state; the times and peaks belong to that
very sample of the physical device. -/
noncomputable def checked (iv ending : Buffer) (image : Code) (tape : Buffer)
    (fuel : Nat) : PMF (Sample κ n) :=
  (keygen κ).bind fun k =>
    ((runDevice iv ending k image tape fuel).map (Option.map (Finish.relabel decode))).bind
      fun f => (check RandomOracle.oracle k (read f)).map (Prod.mk f)

include W in
theorem checked_eq :
    checked initial.toList terminal.toList (link .simulate code) tape fuel =
      measured initial terminal (link .simulate code) tape fuel := by
  rw [checked, measured]
  congr 1
  funext k
  rw [decoded_run initial terminal k W]

variable {s : Settings} (profile : Profile s) {F : InstanceFamily (source s)}
  {A : AdversaryFamily (source s) F} (w : (sourceRuntime profile).Witness F A)

theorem emitted (i : Nat) :
    checked (s.initial i).toList (s.terminal i).toList
      ((wholeReduction profile).mapWitness F A w).code (input i) (profile.fuel i) =
        measured (s.initial i) (s.terminal i) (link .simulate w.code) (input i) (profile.fuel i) :=
  checked_eq _ _ (w.realizes.1 i)

theorem emitted_joint (i : Nat) :
    (checked (s.initial i).toList (s.terminal i).toList
      ((wholeReduction profile).mapWitness F A w).code (input i) (profile.fuel i)).map Prod.snd =
        (MergeJoint.jointGame RandomOracle.oracle (s.initial i) (s.terminal i) [] [] (A i).val).map
          (some ∘ pack) := by
  rw [emitted]
  exact Whole.emitted_joint profile w i

theorem emitted_game (i : Nat) :
    (checked (κ := s.κ i) (n := s.n i) (s.initial i).toList (s.terminal i).toList
      ((wholeReduction profile).mapWitness F A w).code (input i) (profile.fuel i)).map
        (wins (s.messageLimit i) ∘ Prod.snd) =
          romGame (s.messageLimit i) (merge s i (A i)).val := by
  rw [emitted, ← PMF.map_comp, measured_verified]
  exact ((wholeReduction profile).mapWitness F A w).realizes.2 i

theorem emitted_resources (i : Nat) (o : Sample (s.κ i) (s.n i))
    (ho : o ∈ (checked (s.initial i).toList (s.terminal i).toList
      ((wholeReduction profile).mapWitness F A w).code (input i) (profile.fuel i)).support) :
    let image := link .simulate w.code
    ∃ f j, o = (some f, some (pack j)) ∧ f.toObservation = (pack j).prior ∧
      f.time + 1 ≤ duration profile i ∧
      footprint (s := s) image i f j ≤ storage profile image i ∧
      f.calls.countP (fun e => e.1.isLeft) ≤ s.qH i + s.qC i ∧
      f.calls.countP (fun e => e.1.isRight) ≤ s.qT i ∧
      f.calls.length + 1 ≤ queries s i := by
  rw [emitted] at ho
  obtain ⟨f, j, he, hp, _, ht, hs, _, counts⟩ := emitted_bounds profile w i o ho
  exact ⟨f, j, he, hp, ht, hs, counts⟩

end Foundation.Symmetric.SecretPrefixMAC.Whole.Physical
