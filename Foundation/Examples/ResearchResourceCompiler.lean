module

public import Foundation.Crypto.Logic.Polygraph.ResearchGameNormalizer
public import Foundation.Examples.ResearchExecutionLaw
public import Foundation.Crypto.Semantics.Asymptotic.PolynomiallyBounded

/-!
# Compiling directed game proofs to charged physical execution blocks

The target is a sequence of backend labels over a common transition kernel.
A primitive's frame, observed kernel and charged time must be justified by
the backend. Intermediate states are passed to the next label unchanged.
-/

@[expose] public section

namespace Foundation.Examples.ResearchResourceCompiler
open CryptoLogic.Polygraph.Experiment GameCoherence Requirements ResearchGameNormalizer
open Foundation.Probability TimedExecution
open scoped ENNReal
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

variable {V A R B I S : Type} {layout : Layout V A R B}
    {condition : R → Prop} {price : B → ℝ≥0∞}
    {model : Model layout condition price} {tick : S → PMF S}
    {a b c : V}

/-- Executable schedule extraction does not evaluate probabilities. -/
def emit (p : Plan layout a b) : List A := word p []

def time (cap : A → Nat) (code : List A) : Nat := (code.map cap).sum

theorem time_le (cap : A → Nat) (code : List A) (bound : Nat)
    (h : ∀ i ∈ code, cap i ≤ bound) : time cap code ≤ code.length * bound := by
  induction code with
  | nil => simp [time]
  | cons i tail ih =>
    have first := h i (by simp)
    have rest := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    change cap i + time cap tail ≤ (tail.length + 1) * bound
    rw [Nat.succ_mul, Nat.add_comm (cap i)]
    exact Nat.add_le_add rest first

/-- Only labels in the emitted code need the uniform local estimate. -/
theorem polynomial_time (plans : Nat → Plan layout a b) (cap : Nat → A → Nat)
    (bound : Nat → Nat) (short : PolynomiallyBounded (fun n => (emit (plans n)).length))
    (cheap : PolynomiallyBounded bound)
    (localCap : ∀ n, ∀ i ∈ emit (plans n), cap n i ≤ bound n) :
    PolynomiallyBounded (fun n => time (cap n) (emit (plans n))) :=
  PolynomiallyBounded.mono (fun n => time_le _ _ _ (localCap n)) (short.mul cheap)

structure Backend (M : Model layout condition price) (step : S → PMF S) where
  ready : V → S → Prop
  read : (v : V) → S → (M.game v).Outcome
  cap : A → Nat
  issue : A → (s : S) → Block step s
  bounded : ∀ i s, (issue i s).budget ≤ cap i
  returns : ∀ i s, ready (layout.source i) s → ∀ r ∈ (issue i s).outcome.support,
    ready (layout.target i) r.1 ∧ r.1 ∈ (TimedExecution.eval step r.2 s).support
  realizes : ∀ i (h : Holds condition (layout.needs i)) s, ready (layout.source i) s →
    (issue i s).outcome.map (fun r => read (layout.target i) r.1) =
      (M.atom i h).kernel (read (layout.source i) s)

noncomputable section
variable (K : Backend model tick)

/-- The interpreter constructs a block, including its timed operational law. -/
def machine : (code : List A) → (s : S) → {blk : Block tick s // blk.budget ≤ time K.cap code}
  | [], s => ⟨Block.fixed tick 0 s, le_rfl⟩
  | i :: rest, s =>
    ⟨(K.issue i s).compose (fun u => (machine rest u).val) (time K.cap rest)
      (fun mid _ => (machine rest mid.1).property),
      Nat.add_le_add_right (K.bounded i s) _⟩

def run (code : List A) (s : S) := (machine K code s).val

theorem charge (code : List A) (s : S) (r : S × Nat)
    (hr : r ∈ (run K code s).outcome.support) : r.2 ≤ time K.cap code :=
  ((run K code s).bounded r hr).trans (machine K code s).property

theorem run_cons (i : A) (code : List A) (s : S) :
    (run K (i :: code) s).outcome =
      (K.issue i s).outcome.bind fun m =>
        (run K code m.1).outcome.map fun r => (r.1, m.2 + r.2) := by
  simp only [run, machine, Block.compose]

theorem run_nil (s : S) : (run K [] s).outcome = PMF.pure (s, 0) := by
  simp only [run, machine, Block.fixed, TimedExecution.eval, PMF.pure_map]

/-- Execution of a concatenation retains the joint output/time law. -/
theorem run_append (xs ys : List A) (s : S) :
    (run K (xs ++ ys) s).outcome =
      (run K xs s).outcome.bind fun m =>
        (run K ys m.1).outcome.map fun r => (r.1, m.2 + r.2) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append, run_nil, PMF.pure_bind, Nat.zero_add]
    exact (PMF.map_id _).symm
  | cons i rest ih =>
    simp only [List.cons_append, run_cons, ih, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def, Nat.add_assoc]

theorem run_atom (i : A) (s : S) : (run K [i] s).outcome = (K.issue i s).outcome := by
  simp only [run_cons, run_nil, PMF.pure_map, Nat.add_zero]
  exact PMF.bind_pure _

theorem word_append (p : Plan layout a b) (xs : List A) : word p xs = emit p ++ xs := by
  unfold emit
  induction p generalizing xs with
  | identity => rfl
  | atom => rfl
  | seq p q ih jh =>
    simp only [word]
    rw [ih (word q xs), ih (word q []), jh xs, List.append_assoc]

theorem emit_seq (p : Plan layout a b) (q : Plan layout b c) :
    emit (.seq p q) = emit p ++ emit q := word_append p _

variable [DecidableEq R]

structure Correct (p : Plan layout a b) (h : Holds condition (p.needs layout))
    (s : S) : Prop where
  realizes : (run K (emit p) s).outcome.map (fun r => K.read b r.1) =
    (evaluate model p h).kernel (K.read a s)
  returns : ∀ r ∈ (run K (emit p) s).outcome.support,
    K.ready b r.1 ∧ r.1 ∈ (TimedExecution.eval tick r.2 s).support

theorem correct (p : Plan layout a b) (h : Holds condition (p.needs layout))
    (s : S) (hs : K.ready a s) : Correct K p h s := by
  induction p generalizing s with
  | identity a =>
    constructor
    · change ((run K [] s).outcome.map _) = _
      rw [run_nil, PMF.pure_map]; rfl
    · intro r hr
      change r ∈ (run K [] s).outcome.support at hr
      rw [run_nil, PMF.mem_support_pure_iff] at hr
      subst r
      exact ⟨hs, by simp [TimedExecution.eval]⟩
  | atom i =>
    constructor
    · change ((run K [i] s).outcome.map _) = _
      rw [run_atom]
      exact K.realizes i h s hs
    · intro r hr
      change r ∈ (run K [i] s).outcome.support at hr
      rw [run_atom] at hr
      exact K.returns i s hs r hr
  | @seq a b c p q ih jh =>
    have hp := ih (h.restrict Finset.subset_union_left) s hs
    have hq := jh (h.restrict Finset.subset_union_right)
    constructor
    · rw [emit_seq, run_append, PMF.map_bind, evaluate, Path.kernel, ← hp.realizes,
        PMF.bind_map]
      apply Foundation.Probability.bind_congr_of_support
      intro m hm
      simp only [PMF.map_comp, Function.comp_def]
      exact (hq m.1 (hp.returns m hm).1).realizes
    · intro r hr
      rw [emit_seq, run_append, PMF.mem_support_bind_iff] at hr
      obtain ⟨m, hm, tail⟩ := hr
      rw [PMF.mem_support_map_iff] at tail
      obtain ⟨final, hf, rfl⟩ := tail
      have mid := hp.returns m hm
      have last := (hq m.1 mid.1).returns final hf
      refine ⟨last.1, ?_⟩
      rw [TimedExecution.eval_add, PMF.mem_support_bind_iff]
      exact ⟨m.1, mid.2, last.2⟩

/-- The original model supplies the event bound. The backend supplies
execution at the time paired with each output, not just at a fixed horizon. -/
theorem guarantee (p : Plan layout a b) (h : Holds condition (p.needs layout))
    (s : S) (hs : K.ready a s) :
    probabilityGap (model.game a).probability (model.game b).probability ≤
        totalCharge price (p.charges layout) ∧
    (run K (emit p) s).outcome.map (fun r => K.read b r.1) =
      (evaluate model p h).kernel (K.read a s) ∧
    ∀ r ∈ (run K (emit p) s).outcome.support, r.2 ≤ time K.cap (emit p) ∧
       K.ready b r.1 ∧ r.1 ∈ (TimedExecution.eval tick r.2 s).support :=
  ⟨evaluate_sound model p h, (correct K p h s hs).realizes,
    fun r hr => ⟨charge K _ _ _ hr, (correct K p h s hs).returns r hr⟩⟩

/-- A higher comparison yields the same observations. The schedules may
have different durations, so the compiler charges each side separately. -/
theorem compileCell {rels : I → Relator layout}
    (M : HigherModel layout rels condition price) (backend : Backend M.base tick)
    {p q : Plan layout a b} (cell : Cell layout rels p q)
    (h : Holds condition (cell.needs layout rels)) (s : S) (hs : backend.ready a s) :
    (run backend (emit p) s).outcome.map (fun r => backend.read b r.1) =
      (run backend (emit q) s).outcome.map (fun r => backend.read b r.1) ∧
    probabilityGap (M.base.game a).probability (M.base.game b).probability ≤
      totalCharge price (p.charges layout) ∧
    (∀ r ∈ (run backend (emit p) s).outcome.support, r.2 ≤ time backend.cap (emit p) ∧
       backend.ready b r.1 ∧ r.1 ∈ (TimedExecution.eval tick r.2 s).support) ∧
    (∀ r ∈ (run backend (emit q) s).outcome.support, r.2 ≤ time backend.cap (emit q) ∧
       backend.ready b r.1 ∧ r.1 ∈ (TimedExecution.eval tick r.2 s).support) := by
  have hp := guarantee backend p (h.restrict (cell.endpoint_needs layout rels).1) s hs
  have hq := guarantee backend q (h.restrict (cell.endpoint_needs layout rels).2) s hs
  exact ⟨hp.2.1.trans (((evaluateCell_sound M cell h).kernel_eq _).trans hq.2.1.symm),
    hp.1, hp.2.2, hq.2.2⟩

omit [DecidableEq R] in
theorem structural {p q : Plan layout a b} (cell : Structural p q) (s : S) :
    time K.cap (emit p) = time K.cap (emit q) ∧
    (run K (emit p) s).outcome = (run K (emit q) s).outcome := by
  have eq : emit p = emit q := word_eq cell []
  rw [eq]
  exact ⟨rfl, rfl⟩

end

namespace MAC
open ResearchFullExecution
open Foundation.Symmetric.RandomFunctionMAC

inductive Phase where | cold | keyed | done
inductive Label where | seed | call | fused

def routes : Layout Phase Label Empty Empty where
  source
    | .seed | .fused => .cold
    | .call => .keyed
  target
    | .seed => .keyed
    | .call | .fused => .done
  needs _ := ∅
  charges _ := 0

def limits (mask : List Bool) : Label → Nat
  | .seed => setup domain
  | .call => 584 * 8 + 2096 + 3 * mask.length
  | .fused => budget mask

def separate : Plan routes .cold .done := .seq (.atom (layout := routes) Label.seed) (.atom (layout := routes) Label.call)
def linked : Plan routes .cold .done := .atom (layout := routes) Label.fused

def merge : Unit → Relator routes := fun _ =>
  ⟨.cold, .done, separate, linked, ∅, by simp [separate, linked, Plan.charges, routes]⟩

def rewrite : Cell routes merge separate linked := .rule ()

theorem extracted :
    emit separate = [.seed, .call] ∧ emit linked = [.fused] ∧
    time (limits [true, false]) (emit separate) = 16518 ∧
    time (limits [true, false]) (emit linked) = 16518 := ⟨rfl, rfl, rfl, rfl⟩

noncomputable section

def law (mask : List Bool) : Phase → PMF Control
  | .cold => PMF.pure start
  | .keyed => generated mask
  | .done => TimedExecution.eval (step mask) (budget mask) start

def completed (s : Control) : Prop :=
  ∃ f : ConfiguredExecution.Output Unit Unit, s = .serving (ConfiguredExecution.embed f) ∧
    f.2.reverseTrace.length = 4 ∧
    ∃ machine : Machine.Configuration, f.2.control = .running machine ∧ machine.halted = true

def event : Phase → Control → Prop
  | .cold | .keyed => fun _ => True
  | .done => completed

def game (mask : List Bool) (v : Phase) : Observed := ⟨Control, .sample (law mask v), event v⟩

theorem valid (mask : List Bool) (v : Phase) (s : Control) (hs : s ∈ (law mask v).support) :
    event v s := by
  cases v with
  | cold | keyed => trivial
  | done =>
    obtain ⟨_, f, _, _, _, same, post⟩ := full_run mask s hs
    exact ⟨f, same, post.2.2.1, post.1⟩

theorem advance (mask : List Bool) (i : Label) :
    (law mask (routes.source i)).bind (TimedExecution.eval (step mask) (limits mask i)) =
      law mask (routes.target i) := by
  cases i with
  | seed | fused => exact PMF.pure_bind _ _
  | call => exact (TimedExecution.eval_add (step mask) (setup domain) (limits mask .call) start).symm

def transition (mask : List Bool) (i : Label) :
    Step (game mask (routes.source i)) (game mask (routes.target i)) where
  kernel := TimedExecution.eval (step mask) (limits mask i)
  preserve := advance mask i
  bad _ := False
  agree x hx y hy _ := by
    have validTarget : (show Control from y) ∈ (law mask (routes.target i)).support := by
      rw [← advance mask i, PMF.mem_support_bind_iff]
      exact ⟨x, hx, hy⟩
    exact ⟨fun _ => valid mask _ y validTarget, fun _ => valid mask _ x hx⟩
  loss := 0
  bound := by simp [eventProb]

def semantics (mask : List Bool) : Model routes (fun _ => True) (fun _ => 0) where
  game := game mask
  atom i _ := .step (transition mask i)
  atom_loss i _ := by simp [Path.loss, transition, totalCharge, routes]

theorem split_phase (mask : List Bool) (x : Control) :
    (TimedExecution.eval (step mask) (limits mask .seed) x).bind
      (TimedExecution.eval (step mask) (limits mask .call)) =
    TimedExecution.eval (step mask) (limits mask .fused) x := by
  rw [← TimedExecution.eval_add]
  rfl

def higher (mask : List Bool) : HigherModel routes merge (fun _ => True) (fun _ => 0) where
  base := semantics mask
  comparison _ _ _ _ := .generator {
    kernel_eq := by
      intro s
      simp only [merge, separate, linked, evaluate, Path.kernel, semantics, transition]
      exact split_phase mask s
    loss_eq := by simp [merge, separate, linked, evaluate, semantics, transition, Path.loss] }

def service (mask : List Bool) (s : Control) (hs : s ∈ (generated mask).support) :
    Block (step mask) s where
  budget := limits mask .call
  outcome := ((ConfiguredExecution.whole mask silent silent (savedKey mask s) () []).costed
    ()).map (fun r => (.serving (ConfiguredExecution.embed r.1), r.2))
  bounded := by
    intro r hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨result, ht, rfl⟩ := hr
    have bound := (ConfiguredExecution.whole_costed mask silent silent (savedKey mask s)
      () [] result ht).2.1
    rw [(saved_spec mask s hs).2] at bound
    exact bound
  law := by
    intro horizon enough
    obtain ⟨eq, len⟩ := saved_spec mask s hs
    have he := congrArg (TimedExecution.eval (step mask) horizon) eq
    rw [he, dispatch, serve_run, PMF.bind_map]
    let proc := ConfiguredExecution.whole mask silent silent (savedKey mask s) () []
    have h := proc.law () horizon
      (by unfold proc; rw [ConfiguredExecution.whole_budget, len]; exact enough)
    change (TimedExecution.eval _ _ (proc.entry ())).map _ = _
    rw [h, PMF.map_bind]
    apply congrArg (PMF.bind (proc.costed ()))
    funext r
    change _ = TimedExecution.eval (step mask) (horizon - r.2)
      (.serving (ConfiguredExecution.embed r.1))
    rw [serve_run]
    rfl

theorem service_return (mask : List Bool) (s : Control) (hs : s ∈ (generated mask).support)
    (r : Control × Nat) (hr : r ∈ (service mask s hs).outcome.support) :
    step mask r.1 = PMF.pure r.1 ∧ r.1 ∈ (TimedExecution.eval (step mask) r.2 s).support := by
  simp only [service, PMF.mem_support_map_iff] at hr
  obtain ⟨result, ht, rfl⟩ := hr
  obtain ⟨reach, _, post⟩ :=
    ConfiguredExecution.whole_costed mask silent silent (savedKey mask s) () [] result ht
  constructor
  · rw [step, ConfiguredExecution.stopped_absorbing mask silent silent (savedKey mask s) ()
      [] _ post, PMF.pure_map]
  · have he := congrArg (TimedExecution.eval (step mask) result.2) (saved_spec mask s hs).1
    rw [he, dispatch, serve_run, PMF.mem_support_map_iff]
    exact ⟨_, reach, rfl⟩

open Classical in
def issue (mask : List Bool) : Label → (s : Control) → Block (step mask) s
  | .seed, s => Block.fixed (step mask) (setup domain) s
  | .call, s =>
    if hs : s ∈ (generated mask).support then service mask s hs else Block.fixed _ 0 _
  | .fused, s =>
    if hs : s = start then hs.symm ▸ fullBlock mask else Block.fixed _ 0 _

theorem issue_bound (mask : List Bool) (i : Label) (s : Control) :
    (issue mask i s).budget ≤ limits mask i := by
  cases i with
  | seed => exact le_rfl
  | call =>
    rw [issue]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  | fused =>
    rw [issue]
    split
    · subst s; exact le_rfl
    · exact Nat.zero_le _

theorem issue_spec (mask : List Bool) (i : Label) (s : Control)
    (hs : s ∈ (law mask (routes.source i)).support) :
    (issue mask i s).outcome.map Prod.fst = TimedExecution.eval (step mask) (limits mask i) s ∧
    ∀ r ∈ (issue mask i s).outcome.support, r.1 ∈ (TimedExecution.eval (step mask) r.2 s).support := by
  cases i with
  | seed =>
    constructor
    · simp only [issue, Block.fixed, PMF.map_comp, Function.comp_def]
      exact PMF.map_id _
    · intro r hr
      simp only [issue, Block.fixed, PMF.mem_support_map_iff] at hr
      obtain ⟨_, h, rfl⟩ := hr
      exact h
  | call =>
    change s ∈ (generated mask).support at hs
    rw [issue, dif_pos hs]
    exact ⟨((service mask s hs).final_law (fun r h => (service_return mask s hs r h).1)
      _ le_rfl).symm, fun r h => (service_return mask s hs r h).2⟩
  | fused =>
    change s ∈ (PMF.pure start).support at hs
    rw [PMF.mem_support_pure_iff] at hs
    subst s
    rw [issue, dif_pos rfl]
    exact ⟨(final_distribution mask _ le_rfl).symm, fun r h => (charged_return mask r h).2.2⟩

def backend (mask : List Bool) : Backend (semantics mask) (step mask) where
  ready v s := s ∈ (law mask v).support
  read _ s := s
  cap := limits mask
  issue := issue mask
  bounded := issue_bound mask
  returns i s hs r hr := by
    refine ⟨?_, (issue_spec mask i s hs).2 r hr⟩
    rw [← advance mask i, PMF.mem_support_bind_iff]
    refine ⟨s, hs, ?_⟩
    rw [← (issue_spec mask i s hs).1, PMF.mem_support_map_iff]
    exact ⟨r, hr, rfl⟩
  realizes i _ s hs := (issue_spec mask i s hs).1

theorem fused_law (mask : List Bool) :
    (run (backend mask) (emit linked) start).outcome = (fullBlock mask).outcome := by
  change (run (backend mask) [Label.fused] start).outcome = _
  rw [run_atom]
  change (issue mask .fused start).outcome = _
  rw [issue, dif_pos rfl]

/-- The two labels preserve the variable return time of the public
controller, not merely its final state at the worst-case horizon. -/
theorem separate_law (mask : List Bool) :
    (run (backend mask) (emit separate) start).outcome = (fullBlock mask).outcome := by
  change (run (backend mask) ([Label.seed] ++ [Label.call]) start).outcome = _
  rw [run_append]
  simp only [run_atom, backend, issue, Block.fixed, PMF.bind_map, fullBlock, charges]
  apply Foundation.Probability.bind_congr_of_support
  intro mid hm
  change mid ∈ (generated mask).support at hm
  simp only [Function.comp_def, dif_pos hm, service, PMF.map_comp]

theorem merge_preserves_time (mask : List Bool) :
    (run (backend mask) (emit separate) start).outcome =
    (run (backend mask) (emit linked) start).outcome :=
  (separate_law mask).trans (fused_law mask).symm

theorem mac_execution (mask : List Bool) (r : Control × Nat)
    (hr : r ∈ (run (backend mask) (emit separate) start).outcome.support) :
    9764 ≤ r.2 ∧ r.2 ≤ time (limits mask) (emit separate) ∧
    completed r.1 ∧ r.1 ∈ (TimedExecution.eval (step mask) r.2 start).support := by
  have ready : (backend mask).ready Phase.cold start := by
    change start ∈ (PMF.pure start).support
    simp
  have ht := (compileCell (higher mask) (backend mask) rewrite (fun _ _ => trivial)
    start ready).2.2.1 r hr
  rw [separate_law] at hr
  exact ⟨(charged_range mask r hr).1, ht.1, valid mask .done r.1 ht.2.1, ht.2.2⟩

end
end MAC
end Foundation.Examples.ResearchResourceCompiler
