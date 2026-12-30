module

public import Foundation.Symmetric.RandomFunctionMAC.ConfiguredCorrectness

/-!
# Precompute a complete MAC key and then run the linked caller

One outer clock first initializes all eight entries of a random-function key
with the native cache program. Fixed slots include any idle ticks at native
halt. A charged handoff forwards the actual tape and control frame. The
continuing backend then serves the four calls of the linked caller.
-/

@[expose] public section

namespace Foundation.Examples.ResearchFullExecution
open Foundation.Hash.Native Foundation.Symmetric
open Foundation.Symmetric.RandomFunctionMAC
open Foundation.Symmetric.RandomFunctionMACNativeCaller
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open CompactRound (Retained)
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
noncomputable section

abbrev Server := SimulatorQueryLoading.Control Unit
abbrev Saved := Configuration Unit
abbrev Body := CompactRound.Control Unit Unit

def silent : BitOracle Unit := fun _ _ => PMF.pure ((), [])

def initialMachine : Machine.Configuration := { inputTape := Tape.ofBits [false] }

def empty : Retained Unit where
  table := []
  saved := NativeCode.frame () [] initialMachine
  machine := initialMachine
  hControl := rfl
  tableLayout := Tape.Equivalent.refl _

def domain : List Message := [0, 1, 2, 3, 4, 5, 6, 7]

def slot : Nat := 146 * 7 + 195

inductive Control where
  | generating (remaining : List Message) (ticks : Nat) (server : Server)
  | serving (frame : Body)

def beginRequest (saved : Saved) (message : Message) : Server :=
  .admitting saved.state (SimulatorQueryService.retainedMachine saved.control)
    saved.reverseTrace (encodeMessage message)

def dispatch : List Message → Saved → Control
  | [], saved => .serving (.source saved ⟨(), .running {}, []⟩)
  | msg :: rest, saved => .generating rest slot (beginRequest saved msg)

def step (mask : List Bool) : Control → PMF Control
  | .generating rest (ticks + 1) server =>
      (CompactQuery.step silent server).map (.generating rest ticks)
  | .generating rest 0 server =>
      PMF.pure (dispatch rest (SimulatorQueryService.exitRead server).1)
  | .serving body =>
      (ConfiguredRound.step (ConfiguredChecked.callerCode mask) silent silent body).map .serving

theorem slot_run (mask : List Bool) (rest : List Message) (ticks : Nat) (server : Server) :
    TimedExecution.eval (step mask) ticks (.generating rest ticks server) =
      (TimedExecution.eval (CompactQuery.step silent) ticks server).map
        (.generating rest 0) := by
  induction ticks generalizing server with
  | zero => simp [TimedExecution.eval, PMF.pure_map]
  | succ ticks ih => simp only [TimedExecution.eval, step, PMF.bind_map, PMF.map_bind,
      ih, Function.comp_def]

theorem serve_run (mask : List Bool) (ticks : Nat) (frame : Body) :
    TimedExecution.eval (step mask) ticks (.serving frame) =
      (TimedExecution.eval (ConfiguredRound.step (ConfiguredChecked.callerCode mask)
          silent silent) ticks frame).map .serving := by
  induction ticks generalizing frame with
  | zero => simp [TimedExecution.eval, PMF.pure_map]
  | succ ticks ih => simp only [TimedExecution.eval, step, PMF.bind_map, PMF.map_bind,
      ih, Function.comp_def]

theorem slot_exact (ret : Retained Unit) (msg : Message)
    (size : ret.table.length ≤ 7) :
    TimedExecution.eval (CompactQuery.step silent) slot (beginRequest ret.saved msg) =
      TimedExecution.eval (CompactQuery.step silent) (CompactQuery.steps msg ret.table)
        (.admitting ret.saved.state ret.machine ret.saved.reverseTrace (encodeMessage msg)) := by
  have bound := CompactQuery.steps_budget msg ret.table 7 size
  have eq : beginRequest ret.saved msg = SimulatorQueryLoading.Control.admitting
      ret.saved.state ret.machine ret.saved.reverseTrace (encodeMessage msg) := by
    simp [beginRequest, ret.hControl, SimulatorQueryService.retainedMachine]
  rw [eq, show slot = CompactQuery.steps msg ret.table +
      (slot - CompactQuery.steps msg ret.table) from
        (Nat.add_sub_of_le bound).symm, TimedExecution.eval_add]
  conv_rhs => rw [← PMF.bind_pure (TimedExecution.eval (CompactQuery.step silent)
    (CompactQuery.steps msg ret.table)
    (.admitting ret.saved.state ret.machine ret.saved.reverseTrace (encodeMessage msg)))]
  rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
  congr 1
  funext middle hm
  obtain ⟨actual, same, halt⟩ :=
    CompactQuery.native_halts silent ret.saved.state ret.machine ret.saved.reverseTrace
      msg ret.table ret.tableLayout middle hm
  subst middle
  exact Block.eval_of_absorbing _ (CompactPacket.native_absorbing silent (.executing (NativeCode.frame ret.saved.state ret.saved.reverseTrace actual)) halt) _

theorem missing (ret : Retained Unit) (msg : Message)
    (fresh : Backend.key msg ∉ ret.table.map Prod.fst) :
    ret.table.lookup (Backend.key msg) = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  have ne : Backend.key msg ≠ p.1 := fun h => fresh (List.mem_map.mpr ⟨p, hp, h.symm⟩)
  simp [ne]

/-- The value physically prepended to the tape is a fresh uniform byte. -/
theorem uniform_slot (ret : Retained Unit) (msg : Message)
    (size : ret.table.length ≤ 7)
    (fresh : Backend.key msg ∉ ret.table.map Prod.fst) :
    (TimedExecution.eval (CompactQuery.step silent) slot (beginRequest ret.saved msg)).map
        (SimulatorQueryLoading.observe SimulatorDispatchQueryLoading.view) =
      (uniform (Bits 8)).map (fun value =>
        some (ret.saved.state, ret.saved.reverseTrace,
          some (SimulatorLookup.tableBits ((Backend.key msg, value) :: ret.table),
            value.toList))) := by
  rw [slot_exact ret msg size, CompactQuery.native_run silent _ _ _ msg _ ret.tableLayout]
  unfold Backend.request
  rw [SimulatorDispatchQueryLoading.native_run silent _ _ _ _ _ ret.tableLayout (by decide)
      _ SimulatorDispatchQueryLoading.view_equivalent,
    show (fun frame : Configuration Unit => some (SimulatorDispatchQueryLoading.view frame)) =
      some ∘ SimulatorDispatchQueryLoading.view by rfl, ← PMF.map_comp,
    SimulatorDispatchQueryLoading.result_view, missing ret msg fresh]
  exact PMF.map_comp _ _ _

theorem installed (ret : Retained Unit) (msg : Message)
    (size : ret.table.length ≤ 7)
    (fresh : Backend.key msg ∉ ret.table.map Prod.fst)
    (out : Server)
    (ho : out ∈ (TimedExecution.eval (CompactQuery.step silent) slot
      (beginRequest ret.saved msg)).support) :
    ∃ next : Retained Unit, next.saved = (SimulatorQueryService.exitRead out).1 ∧
      ∃ value : Bits 8, next.table = (Backend.key msg, value) :: ret.table := by
  have miss := missing ret msg fresh
  rw [slot_exact ret msg size] at ho
  obtain ⟨value, _, actual, same, _, layout, _⟩ :=
    CompactQuery.native_retained silent ret.saved.state ret.machine ret.saved.reverseTrace
      msg ret.table ret.tableLayout out ho
  subst out
  simp only [miss, Option.isSome_none, Bool.false_eq_true, if_false] at layout
  exact ⟨⟨_, NativeCode.frame ret.saved.state ret.saved.reverseTrace actual, actual,
    rfl, layout⟩, rfl, value, rfl⟩

def setup (todo : List Message) : Nat := todo.length * (slot + 1)

theorem initialized (mask : List Bool) (todo : List Message) (ret : Retained Unit)
    (space : ret.table.length + todo.length ≤ 8)
    (distinct : todo.Nodup)
    (fresh : ∀ msg ∈ todo, Backend.key msg ∉ ret.table.map Prod.fst)
    (out : Control)
    (ho : out ∈ (TimedExecution.eval (step mask) (setup todo)
      (dispatch todo ret.saved)).support) :
    ∃ key : Retained Unit, out = dispatch [] key.saved ∧
      key.table.map Prod.fst = todo.reverse.map Backend.key ++ ret.table.map Prod.fst := by
  induction todo generalizing ret with
  | nil =>
    change out ∈ (PMF.pure (dispatch [] ret.saved)).support at ho
    exact ⟨ret, (PMF.mem_support_pure_iff _ _).mp ho, rfl⟩
  | cons msg rest ih =>
    rw [List.nodup_cons] at distinct
    rw [List.length_cons] at space
    have sum : setup (msg :: rest) = slot + (1 + setup rest) := by
      simp only [setup, List.length_cons, Nat.succ_mul]
      omega
    rw [sum, TimedExecution.eval_add, dispatch, slot_run, PMF.mem_support_bind_iff] at ho
    obtain ⟨mid, hm, tail⟩ := ho
    rw [PMF.mem_support_map_iff] at hm
    obtain ⟨server, hs, rfl⟩ := hm
    obtain ⟨next, saved, value, table⟩ := installed ret msg (by omega)
      (fresh msg (by simp)) server hs
    rw [Nat.add_comm 1, TimedExecution.eval, step, PMF.pure_bind, ← saved] at tail
    have hnext : ∀ m ∈ rest, Backend.key m ∉ next.table.map Prod.fst := by
      intro m hm
      have ne : m ≠ msg := fun h => distinct.1 (h ▸ hm)
      have hk := Backend.key_injective.ne ne
      simp [table, hk, fresh m (List.mem_cons_of_mem _ hm)]
    obtain ⟨key, final, layout⟩ := ih next (by rw [table, List.length_cons]; omega)
      distinct.2 hnext tail
    exact ⟨key, final, by rw [layout, table]; simp⟩

def budget (mask : List Bool) : Nat := setup domain + (584 * 8 + 2096 + 3 * mask.length)

theorem full_run (mask : List Bool) (out : Control)
    (ho : out ∈ (TimedExecution.eval (step mask) (budget mask)
      (dispatch domain empty.saved)).support) :
    ∃ (key : Retained Unit) (final : ConfiguredExecution.Output Unit Unit),
      key.table.map Prod.fst = domain.reverse.map Backend.key ∧
      dispatch [] key.saved ∈ (TimedExecution.eval (step mask) (setup domain)
        (dispatch domain empty.saved)).support ∧
      final ∈ ((ConfiguredExecution.whole mask silent silent key () []).semantics ()).support ∧
      out = .serving (ConfiguredExecution.embed final) ∧
      ConfiguredExecution.Post key () [] 4 final := by
  rw [budget, TimedExecution.eval_add, PMF.mem_support_bind_iff] at ho
  obtain ⟨mid, hm, tail⟩ := ho
  obtain ⟨key, rfl, layout⟩ := initialized mask domain empty (by decide)
    (by decide) (fun _ _ => by simp [empty]) mid hm
  have size : key.table.length = 8 := by
    simpa [domain, empty] using congrArg List.length layout
  rw [dispatch, serve_run, ConfiguredExecution.whole_run mask silent silent key () []
    _ (by rw [size]), PMF.mem_support_map_iff] at tail
  obtain ⟨frame, hf, rfl⟩ := tail
  rw [PMF.mem_support_map_iff] at hf
  obtain ⟨final, hs, rfl⟩ := hf
  exact ⟨key, final, layout, hm, hs, rfl, ConfiguredExecution.whole_post mask silent silent key () []
    final hs⟩

/-- The observed output also occurs at the charged duration, before any
remaining whole-run horizon is spent at the stopped state. -/
theorem full_costed (mask : List Bool) (out : Control)
    (ho : out ∈ (TimedExecution.eval (step mask) (budget mask)
      (dispatch domain empty.saved)).support) :
    ∃ (key : Retained Unit) (final : ConfiguredExecution.Output Unit Unit) (ticks : Nat),
      key.table.map Prod.fst = domain.reverse.map Backend.key ∧
      dispatch [] key.saved ∈ (TimedExecution.eval (step mask) (setup domain)
        (dispatch domain empty.saved)).support ∧
      (final, ticks) ∈ ((ConfiguredExecution.whole mask silent silent key () []).costed
        ()).support ∧
      setup domain + ticks ≤ budget mask ∧
      out ∈ (TimedExecution.eval (step mask) (setup domain + ticks)
        (dispatch domain empty.saved)).support ∧
      out = .serving (ConfiguredExecution.embed final) ∧
      ConfiguredExecution.Post key () [] 4 final := by
  obtain ⟨key, final, layout, hm, hs, rfl, post⟩ := full_run mask out ho
  rw [← Procedure.correct, PMF.mem_support_map_iff] at hs
  obtain ⟨⟨result, ticks⟩, ht, heq⟩ := hs
  change result = final at heq
  subst result
  have size : key.table.length = 8 := by
    simpa [domain, empty] using congrArg List.length layout
  obtain ⟨reach, bound, _⟩ :=
    ConfiguredExecution.whole_costed mask silent silent key () [] (final, ticks) ht
  rw [size] at bound
  refine ⟨key, final, ticks, layout, hm, ht, Nat.add_le_add_left bound _, ?_, rfl, post⟩
  rw [TimedExecution.eval_add, PMF.mem_support_bind_iff]
  refine ⟨_, hm, ?_⟩
  rw [dispatch, serve_run, PMF.mem_support_map_iff]
  exact ⟨_, reach, rfl⟩

def remaining : Control → Nat
  | .generating todo ticks _ => setup todo + ticks + 1
  | .serving _ => 0

theorem remaining_dispatch (todo : List Message) (saved : Saved) :
    remaining (dispatch todo saved) = setup todo := by
  cases todo with
  | nil => rfl
  | cons => simp only [dispatch, remaining, setup, List.length_cons, Nat.succ_mul]; omega

theorem countdown (mask : List Bool) (start finish : Control)
    (h : finish ∈ (step mask start).support) : remaining finish = remaining start - 1 := by
  cases start with
  | generating rest ticks server =>
    cases ticks with
    | zero =>
      rw [step, PMF.mem_support_pure_iff] at h
      rw [h, remaining_dispatch, remaining]; omega
    | succ ticks =>
      rw [step, PMF.mem_support_map_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      simp [remaining, Nat.add_assoc]
  | serving frame =>
    rw [step, PMF.mem_support_map_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl

theorem remaining_eval (mask : List Bool) (ticks : Nat) (start finish : Control)
    (h : finish ∈ (TimedExecution.eval (step mask) ticks start).support) :
    remaining finish = remaining start - ticks := by
  induction ticks generalizing start with
  | zero =>
    rw [TimedExecution.eval, PMF.mem_support_pure_iff] at h
    rw [h, Nat.sub_zero]
  | succ ticks ih =>
    rw [TimedExecution.eval, PMF.mem_support_bind_iff] at h
    obtain ⟨mid, hm, ht⟩ := h
    rw [ih mid ht, countdown mask start mid hm]; omega

theorem no_early_start (mask : List Bool) (ticks : Nat) (body : Body)
    (h : Control.serving body ∈ (TimedExecution.eval (step mask) ticks
      (dispatch domain empty.saved)).support) : setup domain ≤ ticks := by
  have rem := remaining_eval mask ticks _ _ h
  rw [remaining_dispatch, remaining] at rem
  exact Nat.sub_eq_zero_iff_le.mp rem.symm

theorem concrete : setup domain = 9744 ∧ budget [true, false] = 16518 := by decide

/-- Lower bound witness for one complete server cycle per response:
admission, computation, export, delivery, resumption. -/
def progress : Body → Nat
  | .source _ f => 5 * f.reverseTrace.length
  | .processing _ _ t _ (.admitting ..) => 5 * t.length + 1
  | .processing _ _ t _ (.running (.computing _)) => 5 * t.length + 2
  | .processing _ _ t _ (.running (.exporting ..)) => 5 * t.length + 3
  | .returning _ _ _ t _ => 5 * t.length - 1

theorem trace_preserved (code : Code) (f g : Saved)
    (notWaiting : ∀ c r, f.control ≠ .awaiting c r)
    (h : g ∈ (Reification.timedStep code silent f).support) :
    g.reverseTrace = f.reverseTrace := by
  unfold Reification.timedStep at h
  split at h
  · rw [PMF.mem_support_pure_iff] at h; subst g; rfl
  · unfold Reification.perform at h
    split at h
    · rw [PMF.mem_support_pure_iff] at h; subst g; rfl
    · rw [PMF.mem_support_map_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl
    · rename_i c r bad
      apply False.elim
      apply notWaiting c r
      simp only [Reification.action, transition] at bad
      split at bad <;> simp_all only [Transition.oracleCall.injEq, reduceCtorEq]
      all_goals repeat' first | split at bad | contradiction

theorem progress_step (code : Code) (a b : Body)
    (h : b ∈ (ConfiguredRound.step code silent silent a).support) :
    progress b ≤ progress a + 1 := by
  simp only [ConfiguredRound.step, PacketResponseSource.step] at h
  cases a with
  | source retained frame =>
    by_cases hw : ∃ c r, frame.control = .awaiting c r
    · obtain ⟨c, r, hw⟩ := hw
      simp only [hw, PMF.mem_support_pure_iff] at h
      subst b
      exact le_rfl
    · push Not at hw
      have plain : b ∈ ((Reification.timedStep code silent frame).map
          (PacketResponseSource.Control.source retained : Saved → Body)).support := by
        cases hc : frame.control <;> simp_all
      rw [PMF.mem_support_map_iff] at plain
      obtain ⟨next, hn, rfl⟩ := plain
      simp [progress, trace_preserved code frame next hw hn]
  | processing caller state tr msg component =>
    cases component with
    | admitting =>
      simp only [CompactPacket.ready, CompactPacket.step, PMF.pure_map,
        PMF.mem_support_pure_iff] at h
      subst b
      exact le_rfl
    | running comp =>
      cases ready : CompactPacket.ready (CompactPacket.Control.running comp) with
      | none =>
        simp only [ready, CompactPacket.step, PMF.map_comp, PMF.mem_support_map_iff] at h
        obtain ⟨next, _, rfl⟩ := h
        cases next <;> cases comp <;> simp [progress]
      | some pair =>
        obtain ⟨ret, packet⟩ := pair
        simp only [ready, PMF.mem_support_pure_iff] at h
        subst b
        cases comp with
        | computing => contradiction
        | exporting => simp [progress]; omega
  | returning saved caller state tr loader =>
    cases loader <;> simp only [PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h
    all_goals obtain ⟨_, _, rfl⟩ := h
    all_goals simp [progress] <;> omega

theorem progress_eval (code : Code) (ticks : Nat) (a b : Body)
    (h : b ∈ (TimedExecution.eval (ConfiguredRound.step code silent silent) ticks a).support) :
    progress b ≤ progress a + ticks := by
  induction ticks generalizing a with
  | zero =>
    rw [TimedExecution.eval, PMF.mem_support_pure_iff] at h
    simp [h]
  | succ ticks ih =>
    rw [TimedExecution.eval, PMF.mem_support_bind_iff] at h
    obtain ⟨mid, hm, hb⟩ := h
    have first := progress_step code a mid hm
    have rest := ih mid hb
    omega

theorem four_services (mask : List Bool) (key : Retained Unit)
    (final : ConfiguredExecution.Output Unit Unit) (ticks : Nat)
    (ht : (final, ticks) ∈ ((ConfiguredExecution.whole mask silent silent key () []).costed
      ()).support) : 20 ≤ ticks := by
  obtain ⟨reach, _, post⟩ :=
    ConfiguredExecution.whole_costed mask silent silent key () [] (final, ticks) ht
  have h := progress_eval _ ticks _ _ reach
  change 5 * final.2.reverseTrace.length ≤ 5 * 0 + ticks at h
  have length : final.2.reverseTrace.length = 4 := post.2.2.1
  simpa [length] using h

/-- Fixed two-bit analysis mask. The lower bound applies to the charged
witness, not a claim about the earliest visit to an arbitrary given frame. -/
theorem concrete_costed (out : Control)
    (ho : out ∈ (TimedExecution.eval (step [true, false]) 16518
      (dispatch domain empty.saved)).support) :
    ∃ ticks : Nat, 9764 ≤ ticks ∧ ticks ≤ 16518 ∧
      out ∈ (TimedExecution.eval (step [true, false]) ticks
        (dispatch domain empty.saved)).support ∧
      ∃ final : ConfiguredExecution.Output Unit Unit,
        out = .serving (ConfiguredExecution.embed final) ∧
        final.2.reverseTrace.length = 4 ∧
        ∃ machine : Machine.Configuration, final.2.control = .running machine ∧
          machine.halted = true := by
  obtain ⟨key, final, ticks, _, _, ht, bound, reach, same, post⟩ :=
    full_costed [true, false] out ho
  have low := four_services [true, false] key final ticks ht
  exact ⟨9744 + ticks, Nat.add_le_add_left low 9744, bound, reach, final, same,
    post.2.2.1, post.1⟩

end
end Foundation.Examples.ResearchFullExecution
