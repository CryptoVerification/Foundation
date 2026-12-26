import Foundation.Crypto.Semantics.Oracle.ServiceCompiler
import Foundation.Crypto.Semantics.Oracle.RequestExport
import Foundation.Crypto.Semantics.Oracle.ResponseLoading
import Foundation.Constructions.Symmetric.SecretPrefixMACPublicCompression
import Foundation.Constructions.Hash.NativeSimulatorTerminalHashCall

/-! Fixed callers for the linked service. One submits a constant empty
answer. The other programs forward a single reply from the public hash,
signing or compression port. Each uses native tape instructions, the
ordinary transfer controller and the source-only implementation contract. -/
namespace Foundation.Examples.ServiceCaller

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Symmetric Foundation.Symmetric.SecretPrefixMAC
open Foundation.Hash.Native
set_option backward.isDefEq.respectTransparency false

/-- Bound the encoded local configuration at all remaining steps. -/
def capacity (code : Code) (width fuel : Nat) (c : Frame) :=
  StructuredCodeStorage.bound code (ConfigurationEncoding.pc c.control)
    (ControllerExtent.frameExtent (fun _ => 0) c) fuel 0 width

def space (code : Code) (inputSize width fuel : Nat) :=
  StructuredCodeStorage.bound code 0 (inputSize + 1) fuel 0 width

theorem space_polynomial (code : Code) {size width fuel : Nat → Nat}
    (hs : PolynomiallyBounded size) (hw : PolynomiallyBounded width)
    (ht : PolynomiallyBounded fuel) :
    PolynomiallyBounded (fun i => space code (size i) (width i) (fuel i)) :=
  StructuredCodeStorage.bound_polynomial code PolynomiallyBounded.zero
    (hs.add (PolynomiallyBounded.const 1)) ht PolynomiallyBounded.zero hw

private theorem fits (code : Code) (width fuel : Nat) (c : Frame) :
    localSize c ≤ capacity code width fuel c := by
  have hf := ConfigurationEncoding.frame_extent_length_le Machine.FiniteBitEncoding.unit
    (fun _ => 0) (fun _ => le_rfl) c
  refine le_trans hf ?_
  have h := StructuredCodeStorage.bound_mono code
    (pc := ConfigurationEncoding.pc c.control) (extent := ControllerExtent.frameExtent (fun _ => 0) c)
    (time := 0) (increment := 0) (response := width) le_rfl le_rfl
    (Nat.zero_le fuel) le_rfl le_rfl
  refine le_trans ?_ h
  simp only [StructuredCodeStorage.bound, zero_mul, Nat.add_zero]
  omega

/-- For a single step it suffices to consider an oracle returning this
particular reply. No probability law on replies is assumed. -/
private theorem capacity_step {code : Code} {width fuel : Nat} {c d : Frame}
    (reply : Buffer) (size : reply.length ≤ width) (active : Reification.terminal c.control = false)
    (next : d ∈ (step code (fun _ _ => PMF.pure ((), reply)) c).support) :
    capacity code width fuel d ≤ capacity code width (fuel + 1) c := by
  let oracle : BitOracle Unit := fun _ _ => PMF.pure ((), reply)
  have h : d ∈ (Reification.timedStep code oracle c).support := by
    rw [Reification.timedStep, if_neg (by simp [active]), ← Reification.step_eq_perform]
    exact next
  have hp := EncodedStorage.pc_step code oracle c d h
  have he := ControllerExtent.public_step (fun _ => 0) code oracle 0 width
    (by intro st req ans ha; simp only [oracle, PMF.mem_support_pure_iff] at ha
        subst ans; exact ⟨le_rfl, size⟩) c d h
  let e := ControllerExtent.frameExtent (fun _ : Unit => 0)
  have cap : e d + fuel * (0 + width + 2) ≤ e c + (fuel + 1) * (0 + width + 2) := by
    rw [Nat.succ_mul]
    unfold e
    omega
  have sq := Nat.pow_le_pow_left cap 2
  dsimp only [capacity, StructuredCodeStorage.bound]
  unfold e at cap sq
  rw [Nat.succ_mul fuel (EncodedStorage.addressCap code + 1)]
  omega

section Controller

variable {Q R A : Type} {wire : Codec Q R A} {code : Code} {width fuel : Nat}
  {c d : Frame} {p : Program Q R A}

/-- Continuation form of the implementation predicate with an explicit
polynomial upper bound for the current control state. -/
private def Runs (wire : Codec Q R A) (code : Code) (width fuel : Nat)
    (c : Frame) (p : Program Q R A) : Prop :=
  ∀ room, capacity code width fuel c ≤ room → Implements wire code room fuel c p

private theorem Runs.start {input : Buffer}
    (h : Runs wire code width fuel (.initial () input) p) :
    Implements wire code (space code input.length width fuel) fuel (.initial () input) p := by
  apply h
  refine StructuredCodeStorage.bound_mono code le_rfl ?_ le_rfl le_rfl le_rfl
  cases input <;>
    simp [ControllerExtent.frameExtent, ControllerExtent.traceExtent,
      ControllerExtent.controlExtent, Machine.ControllerExtent.machine,
      Configuration.initial, Machine.Configuration.initial, Machine.Tape.ofBits, Machine.Tape.cells]
  omega

private theorem Runs.localStep (active : Reification.terminal c.control = false)
    (eq : transition code c = .deterministic d) (tail : Runs wire code width fuel d p) :
    Runs wire code width (fuel + 1) c p := by
  intro room hr
  refine .localStep ((fits _ _ _ _).trans hr) eq (tail room (le_trans ?_ hr))
  exact capacity_step [] (Nat.zero_le _) active (by simp [step, eq])

private theorem Runs.submit {a : A} {m : Machine.Configuration}
    (eq : transition code c = .oracleCall m (true :: wire.answer a)) :
    Runs wire code width (fuel + 1) c (.done a) :=
  fun _ hr => .submit ((fits _ _ _ _).trans hr) eq

private theorem Runs.query {q : Q} {k : R → Program Q R A} {m : Machine.Configuration}
    (active : Reification.terminal c.control = false)
    (eq : transition code c = .oracleCall m (false :: wire.query q))
    (size : ∀ r, (wire.response r).length ≤ width)
    (tail : ∀ r, Runs wire code width fuel (resume c m (wire.query q) (wire.response r)) (k r)) :
    Runs wire code width (fuel + 1) c (.query q k) := by
  intro room hr
  refine .query ((fits _ _ _ _).trans hr) eq (fun r => tail r room (le_trans ?_ hr))
  exact capacity_step _ (size r) active (by simp [step, eq, resume, PMF.pure_map])

variable (m : Machine.Configuration) (trace : List (Buffer × Buffer))

private theorem reverseSteps (left right : Buffer)
    (tail : Runs wire code width fuel
      ⟨(), .awaiting m (left.reverse ++ right), trace⟩ p) :
    Runs wire code width (fuel + (left.length + 1))
      ⟨(), .reversing m left right, trace⟩ p := by
  induction left generalizing right with
  | nil => exact Runs.localStep rfl rfl tail
  | cons b bs ih =>
    rw [show fuel + ((b :: bs).length + 1) = (fuel + (bs.length + 1)) + 1 by simp; omega]
    refine Runs.localStep rfl rfl (ih (b :: right) ?_)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using tail

private theorem sendSteps (bits rev : Buffer) (before : List (Option Bool))
    (tail : Runs wire code width fuel
      ⟨(), .reversing m (bits.reverse ++ rev) [], trace⟩ p) :
    Runs wire code width (fuel + (bits.length + 1))
      ⟨(), .sending m (RequestExport.packetTape before [] bits) rev, trace⟩ p := by
  induction bits generalizing before rev with
  | nil => exact Runs.localStep rfl rfl tail
  | cons b bs ih =>
    rw [show fuel + ((b :: bs).length + 1) = (fuel + (bs.length + 1)) + 1 by simp; omega]
    have h := ih (b :: rev) (some b :: before) (by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using tail)
    cases bs <;> exact Runs.localStep rfl rfl h

private theorem send (req : Buffer)
    (tail : Runs wire code width fuel ⟨(), .awaiting m req, trace⟩ p) :
    Runs wire code width (fuel + (2 * req.length + 2))
      ⟨(), .sending m (ResponseLoading.loaded req) [], trace⟩ p := by
  have hr := reverseSteps m trace req.reverse [] (by
    simp only [List.reverse_reverse, List.append_nil]
    exact tail)
  have hs := sendSteps m trace req [] [] (by simpa using hr)
  rw [show fuel + (2 * req.length + 2) =
    fuel + (req.reverse.length + 1) + (req.length + 1) by simp; omega]
  simpa only [List.length_reverse, RequestExport.packetTape, ResponseLoading.loaded,
    ResponseLoading.fromCells] using hs

private theorem rewindSteps (left : Buffer) (current : Option Bool) (right : List (Option Bool))
    (tail : Runs wire code width fuel ⟨(), .running { m with
      outputTape := ResponseLoading.fromCells (left.reverse.map some ++ current :: right) }, trace⟩ p) :
    Runs wire code width (fuel + (left.length + 1))
      ⟨(), .rewinding m ⟨left.map some, current, right⟩, trace⟩ p := by
  induction left generalizing current right with
  | nil => exact Runs.localStep rfl rfl tail
  | cons b bs ih =>
    rw [show fuel + ((b :: bs).length + 1) = (fuel + (bs.length + 1)) + 1 by simp; omega]
    refine Runs.localStep rfl rfl (ih (some b) (current :: right) ?_)
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append] using tail

private theorem loadSteps (remaining before : Buffer)
    (tail : Runs wire code width fuel
      ⟨(), .rewinding m { left := (before ++ remaining).reverse.map some }, trace⟩ p) :
    Runs wire code width (fuel + (2 * remaining.length + 1))
      ⟨(), .loading m remaining { left := before.reverse.map some }, trace⟩ p := by
  induction remaining generalizing before with
  | nil => exact Runs.localStep rfl rfl (by simpa using tail)
  | cons b bs ih =>
    rw [show fuel + (2 * (b :: bs).length + 1) = fuel + (2 * bs.length + 1) + 1 + 1 by simp; omega]
    have h := ih (before ++ [b]) (by simpa using tail)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons] at h
    exact Runs.localStep rfl rfl (Runs.localStep rfl rfl h)

private theorem loadReply (reply : Buffer)
    (tail : Runs wire code width fuel
      ⟨(), .running { m with outputTape := ResponseLoading.loaded reply }, trace⟩ p) :
    Runs wire code width (fuel + (3 * reply.length + 2)) ⟨(), .loading m reply {}, trace⟩ p := by
  have hr := rewindSteps m trace reply.reverse none [] (by
    simp only [List.reverse_reverse]
    exact tail)
  have hl := loadSteps m trace reply [] (by simpa using hr)
  rw [show fuel + (3 * reply.length + 2) =
    fuel + (reply.reverse.length + 1) + (2 * reply.length + 1) by simp; omega]
  simpa only [List.length_reverse, List.reverse_nil, List.map_nil] using hl

end Controller

/-- Four left moves create space before the loaded response. They retain
the final blank, even if the response length is zero. -/
private def prepend (a b c d : Bool) : Code :=
  [.native (.moveLeft .output), .native (.write .output d),
   .native (.moveLeft .output), .native (.write .output c),
   .native (.moveLeft .output), .native (.write .output b),
   .native (.moveLeft .output), .native (.write .output a), .call]

def freeCode : Code := prepend true true false false

private inductive Port where
  | direct (sign : Bool)
  | compression

/-- At PC 4 the compression caller checks the next unary digit. Each
positive digit adds two bits to the request. The sentinel and marker are
already present when the loop starts. -/
private def Port.setup : Port → Code
  | .direct sign => prepend false false sign false
  | .compression =>
    [.native (.moveLeft .output), .native (.write .output false),
     .native (.moveLeft .output), .native (.write .output true),
     .native (.branch .input 11 11 5),
     .native (.moveLeft .output), .native (.write .output true),
     .native (.moveLeft .output), .native (.write .output true),
     .native (.moveRight .input), .native (.jump 4),
     .native (.moveLeft .output), .native (.write .output true),
     .native (.moveLeft .output), .native (.write .output false), .call]

def caller : Code := (Port.direct false).setup ++ freeCode
def signCaller : Code := (Port.direct true).setup ++ freeCode
def compressionCaller : Code := Port.compression.setup ++ freeCode

def answerWire (κ n : Nat) : Machine.FiniteBitEncoding (Message κ × Tag n) :=
  (fixedBits κ).list.prod (fixedBits n)

theorem answer_nil {κ n : Nat} (r : Tag n) :
    (answerWire κ n).encode ([], r) = true :: false :: false :: r.toList := rfl

def free : PublicAttack 1 0 := .done ([], fun _ => false)

def once (κ n : Nat) : PublicAttack κ n :=
  .query (.inl (.inl [])) fun reply => .done ([], reply)

theorem free_budget (lh lm qH qT qC : Nat) : PublicBudget lh lm free qH qT qC :=
  .done _ _ _ _

theorem once_budget (κ n lh lm qH qT qC : Nat) (h : 1 ≤ qH) :
    PublicBudget lh lm (once κ n) qH qT qC := by
  cases qH with
  | zero => omega
  | succ q => exact .hash _ _ q qT qC (Nat.zero_le _) (fun _ => .done _ _ _ _)

private def machine (input : Buffer) (pc : Nat) (bits : Buffer) : Machine.Configuration :=
  ⟨pc, Machine.Tape.ofBits input, ResponseLoading.loaded bits, false⟩

theorem free_implements
    (wire : Codec (PublicRequest 1 0) (Tag 0) (Message 1 × Tag 0)) (input : Buffer)
    (answer : wire.answer ([], fun _ => false) =
      (answerWire 1 0).encode ([], fun _ => false)) :
    Implements wire freeCode (space freeCode input.length 0 20) 20 (.initial () input) free := by
  apply Runs.start
  let packet := [true, true, false, false]
  have sent : Runs wire freeCode 0 11
      ⟨(), .sending (machine input 9 packet) (ResponseLoading.loaded packet) [], []⟩ free := by
    refine send (fuel := 1) _ _ _ ?_
    refine Runs.submit (m := machine input 9 packet) ?_
    rw [answer]
    rfl
  iterate 9 refine Runs.localStep rfl rfl ?_
  exact sent

def onceFuel (n : Nat) := 42 + 5 * n

variable {κ n : Nat}

private theorem answerSteps (port : Port)
    (wire : Codec (PublicRequest κ n) (Tag n) (Message κ × Tag n)) (input : Machine.Tape)
    (trace : List (Buffer × Buffer)) (r : Tag n)
    (answer : wire.answer ([], r) = (answerWire κ n).encode ([], r)) :
    Runs wire (port.setup ++ freeCode) n (20 + 2 * n)
      ⟨(), .running ⟨port.setup.length, input, ResponseLoading.loaded r.toList, false⟩, trace⟩
      (.done ([], r)) := by
  let packet := true :: true :: false :: false :: r.toList
  let m := (⟨port.setup.length + 9, input, ResponseLoading.loaded packet, false⟩ :
    Machine.Configuration)
  have sent : Runs wire (port.setup ++ freeCode) n (11 + 2 * n)
      ⟨(), .sending m (ResponseLoading.loaded packet) [], trace⟩ (.done ([], r)) := by
    rw [show 11 + 2 * n = 1 + (2 * packet.length + 2) by simp [packet]; omega]
    refine send (fuel := 1) _ _ _ ?_
    refine Runs.submit (m := m) ?_
    rw [answer]
    rfl
  rw [show 20 + 2 * n = 11 + 2 * n + 9 by omega]
  unfold m packet at sent
  generalize r.toList = reply at sent ⊢
  cases port <;> (iterate 9 refine Runs.localStep rfl rfl ?_)
  all_goals cases reply <;> exact sent

private theorem exchange (port : Port)
    (wire : Codec (PublicRequest κ n) (Tag n) (Message κ × Tag n)) (input : Machine.Tape)
    (q : PublicRequest κ n) (raw : Buffer)
    (query : wire.query q = raw)
    (response : ∀ r, wire.response r = r.toList)
    (answer : ∀ r, wire.answer ([], r) = (answerWire κ n).encode ([], r)) :
    let packet := false :: raw
    let m := (⟨port.setup.length, input, ResponseLoading.loaded packet, false⟩ :
      Machine.Configuration)
    Runs wire (port.setup ++ freeCode) n (22 + 5 * n + 1 + (2 * packet.length + 2))
      ⟨(), .sending m (ResponseLoading.loaded packet) [], []⟩
      (.query q fun r => .done ([], r)) := by
  intro packet m
  refine send (fuel := 22 + 5 * n + 1) _ _ _ ?_
  refine Runs.query (m := m) rfl ?_ ?_ ?_
  · rw [query]
    rfl
  · intro r
    rw [response, Bits.length_toList]
  · intro r
    rw [response, show 22 + 5 * n = (20 + 2 * n) + (3 * r.toList.length + 2) by
      rw [Bits.length_toList]; omega]
    exact loadReply m _ r.toList (answerSteps port wire input _ r (answer r))

private theorem direct_implements (sign : Bool)
    (wire : Codec (PublicRequest κ n) (Tag n) (Message κ × Tag n)) (input : Buffer)
    (q : PublicRequest κ n) (query : wire.query q = [false, sign, false])
    (response : ∀ r, wire.response r = r.toList)
    (answer : ∀ r, wire.answer ([], r) = (answerWire κ n).encode ([], r)) :
    let code := (Port.direct sign).setup ++ freeCode
    Implements wire code (space code input.length n (onceFuel n)) (onceFuel n)
      (.initial () input) (.query q fun r => .done ([], r)) := by
  intro code
  apply Runs.start
  have sent := exchange (.direct sign) wire (Machine.Tape.ofBits input) q _ query response answer
  rw [show onceFuel n = 22 + 5 * n + 1 + (2 * [false, false, sign, false].length + 2) + 9 by
    simp [onceFuel]; omega]
  iterate 9 refine Runs.localStep rfl rfl ?_
  exact sent

/-- One code works for all widths and all inputs. Response length affects
the number of loader and transfer steps, never the code or its addresses. -/
theorem once_implements
    (wire : Codec (PublicRequest κ n) (Tag n) (Message κ × Tag n)) (input : Buffer)
    (query : wire.query (.inl (.inl [])) =
      [false, false] ++ SimulatorIdealService.hashRequest ([] : List (Bits κ)))
    (response : ∀ r, wire.response r = r.toList)
    (answer : ∀ r, wire.answer ([], r) = (answerWire κ n).encode ([], r)) :
    Implements wire caller (space caller input.length n (onceFuel n)) (onceFuel n)
      (.initial () input) (once κ n) :=
  direct_implements false wire input (.inl (.inl [])) query response answer

def signOnce (κ n : Nat) : PublicAttack κ n :=
  .query (.inl (.inr [])) fun r => .done ([], r)

theorem sign_implements
    (wire : Codec (PublicRequest κ n) (Tag n) (Message κ × Tag n)) (input : Buffer)
    (query : wire.query (.inl (.inr [])) =
      [false, true] ++ SimulatorIdealService.hashRequest ([] : List (Bits κ)))
    (response : ∀ r, wire.response r = r.toList)
    (answer : ∀ r, wire.answer ([], r) = (answerWire κ n).encode ([], r)) :
    Implements wire signCaller (space signCaller input.length n (onceFuel n)) (onceFuel n)
      (.initial () input) (signOnce κ n) :=
  direct_implements true wire input (.inl (.inr [])) query response answer

def compressionInput (n : Nat) : Foundation.Hash.CompressionInput (Bits n) (Bits n) :=
  (fun _ => true, true, fun _ => true)

def compressOnce (n : Nat) : PublicAttack n n :=
  .query (.inr (compressionInput n)) fun r => .done ([], r)

/-- A unary scan costs seven instructions per positive digit. Both
request transfer and reply loading are charged separately. -/
def compressionFuel (n : Nat) := 43 + 16 * n

theorem compressionFuel_polynomial : PolynomiallyBounded compressionFuel :=
  (PolynomiallyBounded.const 43).add ((PolynomiallyBounded.const 16).mul PolynomiallyBounded.id)

private def scanned (seen todo : Nat) : Machine.Tape :=
  { Machine.Tape.ofBits (Machine.encodeSecurityParameter todo) with
    left := List.replicate seen (some true) }

private def body (seen : Nat) : Buffer :=
  List.replicate (2 * seen + 1) true ++ [false]

private def ready (n : Nat) : Frame :=
  let tape := ResponseLoading.loaded (false :: true :: body n)
  ⟨(), .sending ⟨16, scanned n 0, tape, false⟩ tape [], []⟩

/-- The loop invariant records consumed unary input and the whole
partially written packet. The proof works backwards from transfer. -/
private theorem scan {wire : Codec (PublicRequest n n) (Tag n) (Message n × Tag n)}
    {fuel : Nat} {p : PublicAttack n n} (seen todo : Nat)
    (tail : Runs wire compressionCaller n fuel (ready (seen + todo)) p) :
    Runs wire compressionCaller n (fuel + (7 * todo + 6))
      ⟨(), .running ⟨4, scanned seen todo, ResponseLoading.loaded (body seen), false⟩, []⟩ p := by
  induction todo generalizing seen with
  | zero =>
    iterate 6 refine Runs.localStep rfl rfl ?_
    exact tail
  | succ todo ih =>
    rw [show fuel + (7 * (todo + 1) + 6) = fuel + (7 * todo + 6) + 7 by omega]
    have done := ih (seen + 1) (by rw [show seen + 1 + todo = seen + (todo + 1) by omega]; exact tail)
    iterate 7 refine Runs.localStep rfl rfl ?_
    cases todo <;> exact done

theorem compression_implements
    (wire : Codec (PublicRequest n n) (Tag n) (Message n × Tag n))
    (query : wire.query (.inr (compressionInput n)) =
      true :: (List.replicate (2 * n + 1) true ++ [false]))
    (response : ∀ r, wire.response r = r.toList)
    (answer : ∀ r, wire.answer ([], r) = (answerWire n n).encode ([], r)) :
    Implements wire compressionCaller
      (space compressionCaller (Machine.encodeSecurityParameter n).length n (compressionFuel n))
      (compressionFuel n) (.initial () (Machine.encodeSecurityParameter n)) (compressOnce n) := by
  apply Runs.start
  have sent : Runs wire compressionCaller n (33 + 9 * n) (ready (0 + n)) (compressOnce n) := by
    rw [Nat.zero_add, show 33 + 9 * n =
      22 + 5 * n + 1 + (2 * (false :: true :: body n).length + 2) by simp [body]; omega]
    exact exchange .compression wire (scanned n 0) (.inr (compressionInput n))
      (true :: body n) query response answer
  rw [show compressionFuel n = 33 + 9 * n + (7 * n + 6) + 4 by unfold compressionFuel; omega]
  iterate 4 refine Runs.localStep rfl rfl ?_
  have h := scan 0 n sent
  cases n <;> exact h

theorem onceFuel_polynomial {width : Nat → Nat} (h : PolynomiallyBounded width) :
    PolynomiallyBounded (fun i => onceFuel (width i)) :=
  (PolynomiallyBounded.const 42).add ((PolynomiallyBounded.const 5).mul h)

theorem onceSpace_polynomial {size width : Nat → Nat}
    (hs : PolynomiallyBounded size) (hw : PolynomiallyBounded width) :
    PolynomiallyBounded (fun i => space caller (size i) (width i) (onceFuel (width i))) :=
  space_polynomial _ hs hw (onceFuel_polynomial hw)

theorem freeSpace_polynomial {size : Nat → Nat} (hs : PolynomiallyBounded size) :
    PolynomiallyBounded (fun i => space freeCode (size i) 0 20) :=
  space_polynomial _ hs PolynomiallyBounded.zero (PolynomiallyBounded.const 20)

/-- All parameters, including varying request and response types, use
one and the same finite caller. The input length only enters the space
bound. The public reply itself determines the tag width at runtime. -/
theorem once_family (payload digest : Nat → Nat)
    (wire : ∀ i, Codec (PublicRequest (payload i) (digest i)) (Tag (digest i))
      (Message (payload i) × Tag (digest i))) (input : Nat → Buffer)
    (query : ∀ i, (wire i).query (.inl (.inl [])) =
      [false, false] ++ SimulatorIdealService.hashRequest ([] : List (Bits (payload i))))
    (response : ∀ i r, (wire i).response r = r.toList)
    (answer : ∀ i r, (wire i).answer ([], r) = (answerWire (payload i) (digest i)).encode ([], r))
    (hs : PolynomiallyBounded (fun i => (input i).length)) (hw : PolynomiallyBounded digest) :
    PolynomiallyBounded (fun i => onceFuel (digest i)) ∧
    PolynomiallyBounded (fun i => space caller (input i).length (digest i) (onceFuel (digest i))) ∧
    ∀ i, Implements (wire i) caller (space caller (input i).length (digest i) (onceFuel (digest i)))
      (onceFuel (digest i)) (.initial () (input i)) (once (payload i) (digest i)) :=
  ⟨onceFuel_polynomial hw, onceSpace_polynomial hs hw,
    fun i => once_implements (wire i) (input i) (query i) (response i) (answer i)⟩

end Foundation.Examples.ServiceCaller
