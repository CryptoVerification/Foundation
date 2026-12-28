module

public import Foundation.Oracle.CounterWhole
public import Foundation.Oracle.StructuredCodeStorage

/-!
# Bit bounds for a physical counter

Bit bounds on the physical counter-masking controller. Both reverse
traces are stored separately. The caller receives a ciphertext, while
the outer trace records the counter query and the return pad.
-/

@[expose] public section

namespace CryptoOracle.CounterMasking.Storage
open Foundation.Probability Machine

/-- A side bit and the original structurally encoded caller. -/
def compiledEncoding : FiniteBitEncoding Code :=
  (Machine.ConfigurationEncoding.bit.prod Interactive.StructuredCodeStorage.codeEncoding).retract
    (fun c => (c.side, c.program)) (fun data => ⟨data.1, data.2⟩) (by intro c; rfl)

theorem compiled_length (side : Bool) (caller : Interactive.Code) :
    (compiledEncoding.encode (compile side caller)).length =
      3 + (Interactive.StructuredCodeStorage.codeEncoding.encode caller).length := by
  simp [compiledEncoding, compile, Machine.ConfigurationEncoding.bit]

theorem compiled_length_le (side : Bool) (caller : Interactive.Code) :
    (compiledEncoding.encode (compile side caller)).length ≤
      10 * Interactive.EncodedStorage.addressCap caller + 54 * caller.length + 4 := by
  rw [compiled_length]
  have h := Interactive.StructuredCodeStorage.code_length caller
  omega

private abbrev Fields := Nat × Bool × List Bool × List Bool × List Bool

private def pack : Phase → Fields
  | .source => (0, false, [], [], [])
  | .select a b => (1, false, a, b, [])
  | .reverseMask a b => (2, false, a, b, [])
  | .copyCounter a b m => (3, false, a, b, m)
  | .awaiting r m => (4, false, r, m, [])
  | .masking a b c => (5, false, a, b, c)
  | .reverseCipher a b => (6, false, a, b, [])
  | .prependCounter a b => (7, false, a, b, [])
  | .deliver success r => (8, success, r, [], [])

private def unpack : Fields → Phase
  | (0, _, _, _, _) => .source
  | (1, _, a, b, _) => .select a b
  | (2, _, a, b, _) => .reverseMask a b
  | (3, _, a, b, m) => .copyCounter a b m
  | (4, _, r, m, _) => .awaiting r m
  | (5, _, a, b, c) => .masking a b c
  | (6, _, a, b, _) => .reverseCipher a b
  | (7, _, a, b, _) => .prependCounter a b
  | (_, success, r, _, _) => .deliver success r

@[no_expose] def phaseEncoding : FiniteBitEncoding Phase :=
  (Machine.ConfigurationEncoding.unary.prod
    (Machine.ConfigurationEncoding.bit.prod FiniteBitEncoding.bitstring.triple)).retract
    pack unpack (by intro p; cases p <;> rfl)

def phaseSize : Phase → Nat
  | .source => 0
  | .select a b | .reverseMask a b | .awaiting a b | .reverseCipher a b | .prependCounter a b =>
    max a.length b.length
  | .copyCounter a b c | .masking a b c => max a.length (max b.length c.length)
  | .deliver _ r => r.length

theorem phase_length (p : Phase) :
    (phaseEncoding.encode p).length ≤ 5 * phaseSize p + 22 := by
  cases p <;> simp [phaseEncoding, pack, phaseSize, Machine.ConfigurationEncoding.unary,
    Machine.ConfigurationEncoding.bit, FiniteBitEncoding.bitstring, FiniteBitEncoding.triple]
  all_goals omega

def frameEncoding := Interactive.ConfigurationEncoding.frame FiniteBitEncoding.unit

def configurationEncoding : FiniteBitEncoding Configuration :=
  (frameEncoding.prod (FiniteBitEncoding.bitstring.prod (FiniteBitEncoding.bitstring.prod
    (phaseEncoding.prod Interactive.ConfigurationEncoding.trace)))).retract
    (fun c => (c.source, c.capacity, c.counter, c.phase, c.reverseTrace))
    (fun d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩) (by intro c; rfl)

def completeEncoding := compiledEncoding.prod configurationEncoding

theorem roundtrip (code : Code) (state : Configuration) :
    completeEncoding.decode (completeEncoding.encode (code, state)) = some (code, state) :=
  completeEncoding.decode_encode _

def sourceSize (s : Interactive.Configuration Unit) : Nat :=
  max 1 (max (Interactive.ConfigurationEncoding.pc s.control)
    (Interactive.ControllerExtent.frameExtent (fun _ => 0) s))

def size (c : Configuration) : Nat :=
  max (sourceSize c.source) (max c.capacity.length (max c.counter.length
    (max (phaseSize c.phase) (Interactive.ControllerExtent.traceExtent c.reverseTrace))))

theorem initial_size (input capacity : List Bool) :
    size (initial input capacity) ≤ input.length + capacity.length + 2 := by
  have ht := Tape.cells_ofBits_le input
  change max (max 1 (max 0 (max 0 (max (max (Tape.ofBits input).cells 1) 0))))
    (max capacity.length (max 0 (max 0 0))) ≤ _
  omega

theorem frame_length (s : Interactive.Configuration Unit) (cap : Nat) (h : sourceSize s ≤ cap) :
    (frameEncoding.encode s).length ≤ 8 * cap + 72 * (2 * cap ^ 2 + 5 * cap + 1) +
      4 * cap + 100 := by
  have hf := Interactive.ConfigurationEncoding.frame_extent_length_le FiniteBitEncoding.unit
    (fun _ => 0) (by intro _; exact Nat.le_refl _) s
  have he : Interactive.ControllerExtent.frameExtent (fun _ => 0) s ≤ cap :=
    (le_max_right _ _).trans ((le_max_right _ _).trans h)
  have hm := Nat.pow_le_pow_left he 2
  unfold frameEncoding
  unfold sourceSize at h
  omega

theorem trace_length (history : List (List Bool × List Bool)) (cap : Nat)
    (h : Interactive.ControllerExtent.traceExtent history ≤ cap) :
    (Interactive.ConfigurationEncoding.trace.encode history).length ≤
      8 * cap ^ 2 + 4 * cap + 1 := by
  have hl := Interactive.ConfigurationEncoding.trace_length_le history
  have hc := Interactive.ControllerExtent.trace_cells history
  have hn := Interactive.ControllerExtent.trace_length history
  have hs := Nat.pow_le_pow_left h 2
  omega

/-- One cap bounds the source tapes and addresses, both traces, the
capacity and spent counter, and every partially processed data buffer. -/
theorem configuration_length (c : Configuration) (cap : Nat) (h : size c ≤ cap) :
    (configurationEncoding.encode c).length ≤ 296 * cap ^ 2 + 762 * cap + 393 := by
  simp only [size, max_le_iff] at h
  have hf := frame_length c.source cap h.1
  have hp := phase_length c.phase
  have ht := trace_length c.reverseTrace cap h.2.2.2.2
  simp only [configurationEncoding, FiniteBitEncoding.retract_encode_length,
    FiniteBitEncoding.prod_encode_length, FiniteBitEncoding.bitstring, id_eq]
  omega

def increment (code : Code) (width : Nat) : Nat :=
  Interactive.EncodedStorage.addressCap code.program + width + 2

/-- At an ordinary source step the wrapper has not requested a pad.
An empty reply lets us also measure the request when it reaches the
source interface. The actual controller handles that case separately. -/
private noncomputable def emptyOracle : Interactive.BitOracle Unit :=
  fun _ _ => PMF.pure ((), [])

private theorem forwarded (p : Interactive.Code) (s t : Interactive.Configuration Unit)
    (h : t ∈ (Interactive.step p emptyOracle s).support) :
    sourceSize t ≤ sourceSize s + (Interactive.EncodedStorage.addressCap p + 2) := by
  by_cases stop : Interactive.Reification.terminal s.control = true
  · rcases s with ⟨state, ctl, hist⟩
    cases ctl with
    | running m =>
      simp only [Interactive.Reification.terminal] at stop
      simp only [Interactive.step, Interactive.transition, stop, if_true,
        PMF.mem_support_pure_iff] at h
      subst t
      simp only [sourceSize, Interactive.ConfigurationEncoding.pc,
        Interactive.ControllerExtent.frameExtent, Interactive.ControllerExtent.controlExtent]
      omega
    | finished result =>
      simp only [Interactive.step, Interactive.transition, PMF.mem_support_pure_iff] at h
      subst t
      exact Nat.le_add_right _ _
    | _ => simp [Interactive.Reification.terminal] at stop
  have ht : t ∈ (Interactive.Reification.timedStep p emptyOracle s).support := by
    rw [Interactive.Reification.timedStep, if_neg stop, ← Interactive.Reification.step_eq_perform]
    exact h
  have hp := Interactive.EncodedStorage.pc_step p emptyOracle s t ht
  have he := Interactive.ControllerExtent.public_step (fun _ => 0) p emptyOracle 0 0
    (fun state request result hresult => by
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hresult
      exact ⟨le_rfl, le_rfl⟩) s t ht
  unfold sourceSize
  omega

private theorem request_length (p : Interactive.Code) (s : Interactive.Configuration Unit)
    (machine : Machine.Configuration) (request : List Bool)
    (h : Interactive.transition p s = .oracleCall machine request) :
    request.length ≤ sourceSize s + (Interactive.EncodedStorage.addressCap p + 2) := by
  let t : Interactive.Configuration Unit :=
    ⟨(), .loading machine [] {}, (request, []) :: s.reverseTrace⟩
  have ht : t ∈ (Interactive.step p emptyOracle s).support := by
    simp [Interactive.step, h, emptyOracle, t]
  apply le_trans _ (forwarded p s t ht)
  simp only [sourceSize, t, Interactive.ControllerExtent.frameExtent,
    Interactive.ControllerExtent.traceExtent]
  omega

private theorem source_growth (code : Code) (pad : List Bool → List Bool) (width : Nat)
    (s : Interactive.Configuration Unit) (capacity counter : List Bool)
    (hist : List (List Bool × List Bool)) (t : Configuration)
    (h : t ∈ (step code (Whole.bitOracle pad) ⟨s, capacity, counter, .source, hist⟩).support) :
    size t ≤ size ⟨s, capacity, counter, .source, hist⟩ + increment code width := by
  cases ht : Interactive.transition code.program s with
  | deterministic u =>
    simp only [step, transition, ht, PMF.mem_support_pure_iff] at h
    subst t
    have hu := forwarded code.program s u (by simp [Interactive.step, ht])
    simp only [size, increment]
    omega
  | random a b =>
    simp only [step, transition, ht, PMF.mem_support_map_iff] at h
    obtain ⟨bit, hb, rfl⟩ := h
    have hu := forwarded code.program s (if bit then b else a)
      (by rw [Interactive.step, ht]; exact (PMF.mem_support_map_iff ..).mpr ⟨bit, hb, rfl⟩)
    cases bit <;> simp only [size, increment, Bool.false_eq_true, if_false, if_true] at hu ⊢ <;>
      omega
  | oracleCall m req =>
    have hr := request_length code.program s m req ht
    cases capacity <;> simp only [step, transition, ht, PMF.mem_support_pure_iff] at h <;>
      subst t <;> simp only [size, phaseSize, increment, List.length_nil,
        List.length_cons] <;> omega

private theorem delivered (state : Unit) (hist : List (List Bool × List Bool))
    (m : Machine.Configuration) (request reply : List Bool) :
    sourceSize ⟨state, .loading m reply {}, (request, reply) :: hist⟩ ≤
      max (sourceSize ⟨state, .awaiting m request, hist⟩) reply.length + 1 := by
  have ht := Interactive.ControllerExtent.trace_length hist
  simp only [sourceSize, Interactive.ConfigurationEncoding.pc,
    Interactive.ControllerExtent.frameExtent,
    Interactive.ControllerExtent.controlExtent, Interactive.ControllerExtent.traceExtent,
    Tape.cells, List.length_nil]
  omega

private theorem unfinished (s : Interactive.Configuration Unit) :
    sourceSize {s with control := .finished false} ≤ sourceSize s := by
  simp only [sourceSize, Interactive.ConfigurationEncoding.pc,
    Interactive.ControllerExtent.frameExtent,
    Interactive.ControllerExtent.controlExtent]
  omega

private theorem deliver_growth (code : Code) (pad : List Bool → List Bool) (width : Nat)
    (s : Interactive.Configuration Unit) (capacity counter : List Bool)
    (hist : List (List Bool × List Bool)) (flag : Bool) (reply : List Bool) (t : Configuration)
    (h : t ∈ (step code (Whole.bitOracle pad)
      ⟨s, capacity, counter, .deliver flag reply, hist⟩).support) :
    size t ≤ size ⟨s, capacity, counter, .deliver flag reply, hist⟩ + increment code width := by
  have hu := unfinished s
  rcases s with ⟨state, ctl, trace⟩
  cases ctl with
  | awaiting m req =>
    simp only [step, transition, PMF.mem_support_pure_iff] at h
    subst t
    have hs := delivered state trace m req reply
    cases flag <;> simp only [size, phaseSize, increment, Bool.false_eq_true, if_false, if_true,
      List.length_cons] <;> omega
  | _ =>
    simp only [step, transition, PMF.mem_support_pure_iff] at h
    subst t
    dsimp only at hu
    simp only [size, phaseSize, increment]
    omega

private theorem buffer_growth (s : Interactive.Configuration Unit) (capacity counter : List Bool)
    (hist : List (List Bool × List Bool)) (p q : Phase) (code : Code) (width : Nat)
    (hp : phaseSize q ≤ max counter.length (phaseSize p) + 1) :
    size ⟨s, capacity, counter, q, hist⟩ ≤
      size ⟨s, capacity, counter, p, hist⟩ + increment code width := by
  simp only [size, increment]
  omega

/-- A uniform local bound for the actual controller, including arbitrary
intermediate masks, replies and partially reversed data. -/
theorem step_bound (code : Code) (pad : List Bool → List Bool) (width : Nat)
    (hp : ∀ req, (pad req).length ≤ width) (c t : Configuration)
    (h : t ∈ (step code (Whole.bitOracle pad) c).support) :
    size t ≤ size c + increment code width := by
  rcases c with ⟨s, capacity, counter, phase, hist⟩
  cases phase with
  | source => exact source_growth code pad width s capacity counter hist t h
  | deliver flag reply =>
    exact deliver_growth code pad width s capacity counter hist flag reply t h
  | awaiting request mask =>
    simp only [step, transition, Whole.bitOracle, PMF.pure_map, PMF.mem_support_pure_iff] at h
    subst t
    have hw := hp request
    have hh := Interactive.ControllerExtent.trace_length hist
    simp only [size, phaseSize, increment, Interactive.ControllerExtent.traceExtent,
      List.length_nil]
    omega
  | select data acc =>
    cases data with
    | nil =>
      simp only [step, transition, PMF.mem_support_pure_iff] at h
      subst t
      apply buffer_growth
      simp only [phaseSize, List.length_nil]
      omega
    | cons _ rest =>
      cases rest <;> simp only [step, transition, PMF.mem_support_pure_iff] at h <;>
        subst t <;> apply buffer_growth <;> simp only [phaseSize, List.length_nil,
          List.length_cons] <;> omega
  | masking data pads acc =>
    cases data <;> cases pads <;> simp only [step, transition, PMF.mem_support_pure_iff] at h <;>
      subst t <;> apply buffer_growth <;> simp only [phaseSize, List.length_nil,
        List.length_cons] <;> omega
  | reverseMask data _ | copyCounter data _ _ | reverseCipher data _ | prependCounter data _ =>
    cases data <;> simp only [step, transition, PMF.mem_support_pure_iff] at h <;>
      subst t <;> apply buffer_growth <;> simp only [phaseSize, List.length_nil,
        List.length_cons] <;> omega

theorem eval_eq (code : Code) (oracle : Interactive.BitOracle Unit)
    (start : Configuration) (fuel : Nat) :
    eval code oracle start fuel = TimedExecution.eval (step code oracle) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih => simp only [eval_head, TimedExecution.eval, ih]

theorem size_prefix (code : Code) (pad : List Bool → List Bool) (width : Nat)
    (hp : ∀ req, (pad req).length ≤ width) (start : Configuration) (horizon elapsed : Nat)
    (he : elapsed ≤ horizon) (t : Configuration)
    (ht : t ∈ (eval code (Whole.bitOracle pad) start elapsed).support) :
    size t ≤ size start + horizon * increment code width := by
  rw [eval_eq] at ht
  exact TimedExecution.ResourceGrowth.prefix_bound _ size _ (step_bound code pad width hp)
    horizon elapsed he start t ht

/-- Structural length bound for side, source code, and complete configuration. -/
def bound (code : Code) (width initialSize horizon : Nat) : Nat :=
  let cap := initialSize + horizon * increment code width
  2 * (compiledEncoding.encode code).length + 1 + (296 * cap ^ 2 + 762 * cap + 393)

theorem peak (code : Code) (pad : List Bool → List Bool) (width : Nat)
    (hp : ∀ req, (pad req).length ≤ width) (start : Configuration)
    (initialSize : Nat) (hi : size start ≤ initialSize) (horizon elapsed : Nat)
    (he : elapsed ≤ horizon) (t : Configuration)
    (ht : t ∈ (eval code (Whole.bitOracle pad) start elapsed).support) :
    (completeEncoding.encode (code, t)).length ≤ bound code width initialSize horizon := by
  have hs := (size_prefix code pad width hp start horizon elapsed he t ht).trans
    (Nat.add_le_add_right hi _)
  rw [completeEncoding, FiniteBitEncoding.prod_encode_length]
  exact Nat.add_le_add_left (configuration_length _ _ hs) _

theorem bound_polynomial (code : Code) {width initialSize horizon : Nat → Nat}
    (hw : PolynomiallyBounded width) (hi : PolynomiallyBounded initialSize)
    (ht : PolynomiallyBounded horizon) :
    PolynomiallyBounded (fun n => bound code (width n) (initialSize n) (horizon n)) := by
  have hg := ((PolynomiallyBounded.const (Interactive.EncodedStorage.addressCap
        code.program)).add hw).add
    (PolynomiallyBounded.const 2)
  have hc := hi.add (ht.mul hg)
  exact (PolynomiallyBounded.const (2 * (compiledEncoding.encode code).length + 1)).add
    ((((PolynomiallyBounded.const 296).mul (hc.pow 2)).add
      ((PolynomiallyBounded.const 762).mul hc)).add (PolynomiallyBounded.const 393))

end CryptoOracle.CounterMasking.Storage
