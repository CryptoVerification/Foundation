module

public import Foundation.Examples.ServiceCaller
public import Foundation.Symmetric.SecretPrefixMAC.Costs

meta import Foundation.Examples.ServiceCaller
meta import Foundation.Symmetric.SecretPrefixMAC.Costs

/-!
# Complete secret-prefix MAC reductions for two public ports

One fixed caller per public port. Each caller uses a single linked
image at every security parameter, including zero. Hashing and signing
use empty messages. The compression caller reads the unary parameter to
build a terminal request. All three programs submit the returned tag.
-/

@[expose] public section

namespace Foundation.Examples.SecretPrefixMACWholeReduction

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Symmetric Foundation.Symmetric.SecretPrefixMAC
open Foundation.Probability
open scoped ENNReal

/-- Use the same caller for every choice of budgets permitting one public
hash request. No lower bound on payload or digest width is needed. -/
def once (s : Whole.Settings) (hq : ∀ i, 1 ≤ s.qH i) :
    AdversaryFamily (Whole.source s) Whole.family := fun i =>
  ⟨ServiceCaller.once (s.κ i) (s.n i), ServiceCaller.once_budget _ _ _ _ _ _ _ (hq i)⟩

theorem implements_once (s : Whole.Settings) (hq : ∀ i, 1 ≤ s.qH i) (i : Nat) :
    Implements (Whole.wire (s.κ i) (s.n i)) ServiceCaller.caller
      (ServiceCaller.space ServiceCaller.caller (Machine.encodeSecurityParameter i).length
        (s.n i) (ServiceCaller.onceFuel (s.n i)))
      (ServiceCaller.onceFuel (s.n i)) (.initial () (Machine.encodeSecurityParameter i))
      (once s hq i).val :=
  ServiceCaller.once_implements _ _ rfl (fun _ => rfl) (fun _ => rfl)

/-- The actual public controller has exactly the one expected call, and
exposes the reply, resulting state and submitted answer in a single law. -/
theorem observed_once (s : Whole.Settings) (hq : ∀ i, 1 ≤ s.qH i) (i : Nat)
    {State : Type} (world : Whole.Source.World (s.κ i) (s.n i) State)
    (key : Key (s.κ i)) (st : State) :
    Whole.Source.observed world key ServiceCaller.caller (Machine.encodeSecurityParameter i)
      (ServiceCaller.onceFuel (s.n i)) st =
    (world st (.inl [])).map (fun x =>
      some ⟨([], x.2), (x.1, []), [(.inl (.inl []), x.2)]⟩) := by
  rw [Whole.Source.run_eq world key (implements_once s hq i)]
  simp only [once, ServiceCaller.once, Program.run, publicOracle, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, Function.comp_def]
  rfl

/-- The profile is derived from the transfer bound and the encoding
length of the unary input. The fixed code only needs the reply width. -/
def profileFor (s : Whole.Settings) (hk : PolynomiallyBounded s.κ)
    (hn : PolynomiallyBounded s.n) : Whole.Profile s where
  fuel i := ServiceCaller.onceFuel (s.n i)
  room i := ServiceCaller.space ServiceCaller.caller (Whole.input i).length (s.n i)
    (ServiceCaller.onceFuel (s.n i))
  fuelPoly := ServiceCaller.onceFuel_polynomial hn
  roomPoly := ServiceCaller.onceSpace_polynomial Whole.input_polynomial hn
  payloadPoly := hk
  digestPoly := hn

def witnessFor (s : Whole.Settings) (hk : PolynomiallyBounded s.κ)
    (hn : PolynomiallyBounded s.n) (hq : ∀ i, 1 ≤ s.qH i) :
    (Whole.sourceRuntime (profileFor s hk hn)).Witness Whole.family (once s hq) :=
  Whole.witness (profileFor s hk hn) (A := once s hq) ServiceCaller.caller
    (implements_once s hq)

/-- Neither the derivation nor the compiler accepts a security parameter. -/
def image : Code := link .simulate ServiceCaller.caller

theorem extracted :
    Crypto.Proof.run Whole.Logic.proof ServiceCaller.caller =
      [(0, ⟨CryptoLogic.General.Backends.Kind.interactive, image⟩)] :=
  Whole.Logic.run _

theorem load_image : load image = some (.simulate, ServiceCaller.caller) :=
  load_link _ _

#guard ServiceCaller.caller.length == 18 && image.length == 19
#guard match Crypto.Proof.run Whole.Logic.proof ServiceCaller.caller with
  | [(0, ⟨CryptoLogic.General.Backends.Kind.interactive, code⟩)] =>
      load code == some (.simulate, ServiceCaller.caller)
  | _ => false

section Direct

open Foundation.Hash.Native

/-- At the linked port the same reply appears in the answer and in both
histories. This caller uses no compression request, so even the choice of
engine is immaterial to this test. The private table stays empty. -/
theorem linked_once (i : Nat) {State : Type} (engine : Whole.Engine i i State)
    (hash : Oracle (Message i) (Tag i) State) (key : Key i) (st : State) :
    (Whole.execution engine hash key image (Machine.encodeSecurityParameter i)
      (ServiceCaller.onceFuel i) st).map ServiceCompiler.read =
      (hash st []).map (fun x => some (Whole.encodeHistory
        (⟨([], x.2), [], (x.1, []), [((.inl (.inl []), x.2), [(.inl [], x.2)])]⟩ :
          MergeJoint.History i i State))) := by
  let spec : ServiceCompiler.Interface (PublicRequest i i) (Tag i)
      (Whole.Saved i i State) (Request i) (Tag i) := fun s q =>
    (Whole.ports engine hash key .simulate s (Whole.queryWire q)).map fun r =>
      (r.state, ((fixedBits i).decode r.response).getD (fun _ => false), r.calls)
  have hm : Matches (Whole.wire i i) (Whole.ports engine hash key .simulate) spec := by
    intro s q
    rcases q with (m|m)|c <;>
      simp only [spec, Whole.ports, Whole.wire, Whole.queryWire, Whole.direct, PMF.map_comp,
        Function.comp_def, Codec.packet, Whole.directReply, Whole.lowReply,
        SimulatorUniform.decode_value, Option.getD_some, Reply.erase]
  have impl := ServiceCaller.once_implements (Whole.wire i i)
    (Machine.encodeSecurityParameter i) rfl (fun _ => rfl) (fun _ => rfl)
  rw [Whole.execution, image, link, impl.linked_law .simulate _ _
    (Whole.ports engine hash key) hm]
  simp only [spec, ServiceCaller.once, reference, Whole.ports, Whole.wire, Whole.queryWire,
    Whole.direct, SimulatorUniform.decode_blocks, Option.getD_some, Bool.false_eq_true, if_false,
    oracle, PMF.map_comp, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def,
    Whole.directReply, SimulatorUniform.decode_value]
  rfl

end Direct

def settings : Whole.Settings where
  κ i := i
  n i := i
  initial _ _ := true
  terminal _ _ := true
  hashLength i := i
  messageLength i := i
  messageLimit i := i
  qH i := i + 1
  qT i := i + 1
  qC i := i + 1
  blockLimit i := i + 2
  positive := by intro i; omega
  hashBlocks := fun _ => Nat.le_succ _
  signBlocks := fun _ => le_rfl
  finalBlocks := fun _ => le_rfl

theorem growth : Whole.Growth settings where
  hashes := PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
  signatures := PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
  compressions := PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
  blocks := PolynomiallyBounded.id.add (PolynomiallyBounded.const 2)
  digest := Filter.Eventually.of_forall fun _ => le_rfl

theorem available (i : Nat) : 1 ≤ settings.qH i := Nat.succ_pos _

def original : AdversaryFamily (Whole.source settings) Whole.family :=
  once settings available

/-- This family is inside all three budgets before the compiler runs. -/
theorem public_budget (i : Nat) :
    PublicBudget i i (ServiceCaller.once i i) (i + 1) (i + 1) (i + 1) := (original i).property

def merged : AdversaryFamily (Whole.target settings) Whole.family :=
  fun i => Whole.merge settings i (original i)

theorem merged_budget (i : Nat) :
    Budget (i + 1) i (merged i).val (i + 1 + (i + 1)) (i + 1) := by
  simpa only [settings, max_eq_right (Nat.le_succ i)] using (merged i).property

/-- The merged family still forwards exactly one reply. -/
theorem merged_once (i : Nat) :
    (merged i).val = .query (.inl []) (fun r => .done ([], r)) := rfl

def profile := profileFor settings PolynomiallyBounded.id PolynomiallyBounded.id

theorem input_size (i : Nat) : Whole.inputLength settings i = 3 * (i + 1) := by
  rw [Whole.inputLength_eq]
  dsimp only [settings]
  omega

theorem fuel (i : Nat) : profile.fuel i = 42 + 5 * i := rfl

def sourceWitness : (Whole.sourceRuntime profile).Witness Whole.family original :=
  witnessFor settings PolynomiallyBounded.id PolynomiallyBounded.id available

theorem source_code : sourceWitness.code = ServiceCaller.caller := rfl

theorem source_bounds : Whole.SourceBounds profile ServiceCaller.caller :=
  sourceWitness.executes

/-- Measure success on the decoded execution, including key generation
and the final check on the actual state left by the caller. -/
noncomputable def success (i : Nat) : ℝ≥0∞ :=
  eventProb (Whole.Source.game
    (Foundation.Hash.realWorld (settings.initial i) (settings.terminal i)) []
    i ServiceCaller.caller (Whole.input i) (profile.fuel i)) (· = true)

theorem success_eq :
    success = advantageProfile (Whole.source settings) Whole.family original := by
  funext i
  exact congrArg (fun law => eventProb law (· = true)) (sourceWitness.realizes.2 i)

noncomputable def mapped : (Whole.targetRuntime profile).Witness Whole.family merged :=
  (Whole.wholeReduction profile).mapWitness Whole.family original sourceWitness

theorem mapped_code : mapped.code = image :=
  Whole.code_eq profile sourceWitness

theorem executed :
    (Whole.targetRuntime profile).ExecutesWithin Whole.family image ∧
    (Whole.targetRuntime profile).Realizes Whole.family merged image :=
  Whole.Logic.execution (Whole.wholeReduction profile) (Whole.compiler_eq profile)
    original sourceWitness

theorem certified :
    (Whole.certified profile growth).runWitnesses Whole.Logic.proof original
      (CryptoLogic.General.Backends.Interactive.runtimeWitness sourceWitness) =
    [⟨(0 : Fin 1), merged, CryptoLogic.General.Backends.Interactive.runtimeWitness mapped⟩] :=
  Whole.Logic.runWitnesses (Whole.wholeReduction profile) (Whole.compiler_eq profile)
    (Whole.loss_of_growth settings growth) original sourceWitness

theorem emitted :
    ((Whole.certified profile growth).runWitnesses Whole.Logic.proof original
      (CryptoLogic.General.Backends.Interactive.runtimeWitness sourceWitness)).map
        CryptoLogic.General.CertifiedOutput.emitted =
    [(0, ⟨CryptoLogic.General.Backends.Kind.interactive, image⟩)] :=
  Whole.Logic.emitted (Whole.wholeReduction profile) (Whole.compiler_eq profile)
    (Whole.loss_of_growth settings growth) original sourceWitness

theorem measured_joint (i : Nat) :
    (Whole.measured (settings.initial i) (settings.terminal i) image
      (Whole.input i) (profile.fuel i)).map Prod.snd =
      (MergeJoint.jointGame RandomOracle.oracle (settings.initial i) (settings.terminal i)
        [] [] (ServiceCaller.once i i)).map (some ∘ Whole.pack) :=
  Whole.emitted_joint profile sourceWitness i

theorem measured_bounds (i : Nat) : Whole.MeasuredWithin profile image i :=
  Whole.emitted_bounds profile sourceWitness i

theorem bounded (i : Nat) :
    success i ≤ Whole.romBound settings i + Whole.error settings i := by
  rw [success_eq]
  exact Whole.certified_bound profile growth original sourceWitness.admissible i

theorem secure : Negligible success := by
  rw [success_eq]
  exact Whole.certified_secure profile growth growth.digest original sourceWitness.admissible

section OtherPorts

open Foundation.Hash.Native
open MergeJoint.Storage (ROM)

/-- A resource profile for a caller using one oracle port. -/
def portProfile (code : Code) (steps : Nat → Nat) (hp : PolynomiallyBounded steps) :
    Whole.Profile settings where
  fuel := steps
  room i := ServiceCaller.space code (Whole.input i).length i (steps i)
  fuelPoly := hp
  roomPoly := ServiceCaller.space_polynomial code Whole.input_polynomial PolynomiallyBounded.id hp
  payloadPoly := PolynomiallyBounded.id
  digestPoly := PolynomiallyBounded.id

def signingProfile := portProfile ServiceCaller.signCaller ServiceCaller.onceFuel
  (ServiceCaller.onceFuel_polynomial PolynomiallyBounded.id)

def compressionProfile := portProfile ServiceCaller.compressionCaller ServiceCaller.compressionFuel
  ServiceCaller.compressionFuel_polynomial

def signing : AdversaryFamily (Whole.source settings) Whole.family := fun i =>
  ⟨ServiceCaller.signOnce i i, .sign _ _ _ i _ (Nat.zero_le _) (fun _ => .done _ _ _ _)⟩

def compression : AdversaryFamily (Whole.source settings) Whole.family := fun i =>
  ⟨ServiceCaller.compressOnce i, .compression _ _ _ _ i (fun _ => .done _ _ _ _)⟩

def signingWitness : (Whole.sourceRuntime signingProfile).Witness Whole.family signing :=
  Whole.witness signingProfile (A := signing) ServiceCaller.signCaller fun i =>
    ServiceCaller.sign_implements (Whole.wire i i) (Whole.input i) rfl
      (fun _ => rfl) (fun _ => rfl)

theorem compression_packet (i : Nat) :
    (Whole.wire i i).query (.inr (ServiceCaller.compressionInput i)) =
      true :: (List.replicate (2 * i + 1) true ++ [false]) := by
  simp only [Whole.wire, Whole.queryWire, SimulatorIdealService.rawQuery, compressionPacket,
    ServiceCaller.compressionInput, Bits.toList, List.ofFn_const]
  rw [show 2 * i + 1 = i + (i + 1) by omega, List.replicate_add]
  rfl

def compressionWitness : (Whole.sourceRuntime compressionProfile).Witness
    Whole.family compression :=
  Whole.witness compressionProfile (A := compression) ServiceCaller.compressionCaller fun i =>
    ServiceCaller.compression_implements (Whole.wire i i) (compression_packet i)
      (fun _ => rfl) (fun _ => rfl)

def signingImage : Code := link .simulate ServiceCaller.signCaller
def compressionImage : Code := link .simulate ServiceCaller.compressionCaller

#guard signingImage.length == 19 && compressionImage.length == 26
#guard load compressionImage == some (.simulate, ServiceCaller.compressionCaller)
#guard load signingImage == some (.simulate, ServiceCaller.signCaller)

theorem signing_code :
    ((Whole.wholeReduction signingProfile).mapWitness Whole.family signing signingWitness).code =
      signingImage :=
  Whole.code_eq signingProfile signingWitness

theorem compression_code :
    ((Whole.wholeReduction compressionProfile).mapWitness Whole.family compression
      compressionWitness).code = compressionImage :=
  Whole.code_eq compressionProfile compressionWitness

theorem signing_bounds (i : Nat) : Whole.MeasuredWithin signingProfile signingImage i :=
  Whole.emitted_bounds signingProfile signingWitness i

theorem compression_bounds (i : Nat) :
    Whole.MeasuredWithin compressionProfile compressionImage i :=
  Whole.emitted_bounds compressionProfile compressionWitness i

/-- The direct signing port records exactly one signed message. -/
def signedRound (i : Nat) (r : ROM i i × Tag i) : MergeJoint.History i i (ROM i i) :=
  ⟨([], r.2), [], (r.1, [[]]), [((.inl (.inr []), r.2), [(.inr [], r.2)])]⟩

/-- The terminal compression request invokes the lower hash on the empty
message, and inserts the actual returned tag in the retained table. -/
def compressedRound (i : Nat) (r : ROM i i × Tag i) : MergeJoint.History i i (ROM i i) :=
  let q := ServiceCaller.compressionInput i
  ⟨([], r.2), [(q, r.2)], (r.1, []), [((.inr q, r.2), [(.inl [], r.2)])]⟩

theorem signing_history (i : Nat) (key : Key i) :
    MergeJoint.history RandomOracle.oracle key (settings.initial i) (settings.terminal i)
      [] [] [] (ServiceCaller.signOnce i i) =
      (tag RandomOracle.oracle key [] []).map (signedRound i) := by
  simp only [MergeJoint.history, MergeJoint.run, ServiceCaller.signOnce,
    mergeProcedure, Program.run,
    oracle, PMF.pure_map, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rfl

theorem compression_history (i : Nat) (key : Key i) :
    MergeJoint.history RandomOracle.oracle key (settings.initial i) (settings.terminal i)
      [] [] [] (ServiceCaller.compressOnce i) =
      (RandomOracle.oracle [] []).map (compressedRound i) := by
  have found : Foundation.Hash.terminalMessage (settings.initial i) (settings.terminal i)
      [] (ServiceCaller.compressionInput i) = some [] := by
    simp [Foundation.Hash.terminalMessage, Foundation.Hash.messagePrefix, settings,
      ServiceCaller.compressionInput]
  simp only [MergeJoint.history, MergeJoint.run, ServiceCaller.compressOnce, mergeProcedure,
    Foundation.Hash.simulatorProgram]
  erw [List.lookup_nil, found]
  simp only [Program.inline, simulatorROMHandler,
    Program.bind, Program.run, oracle, PMF.pure_map, PMF.bind_map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def]
  rfl

/-- The signing example returns the tag for the very message it signed.
The prior signed list survives until the final freshness check. -/
theorem signing_joint (i : Nat) :
    (Whole.measured (settings.initial i) (settings.terminal i) signingImage
      (Whole.input i) (signingProfile.fuel i)).map Prod.snd =
      (keygen i).bind fun k =>
        (tag RandomOracle.oracle k [] []).bind fun r =>
          (tag RandomOracle.oracle k r.1 []).map fun t =>
            some (Whole.pack ⟨k, signedRound i r, t.1, t.2⟩) := by
  erw [← signing_code, Whole.emitted_joint, MergeJoint.jointGame, PMF.map_bind]
  congr 1
  funext k
  have h := signing_history i k
  change MergeJoint.history RandomOracle.oracle k (settings.initial i) (settings.terminal i)
      [] [] [] (signing i).val = _ at h
  erw [h, PMF.bind_map, PMF.map_bind]
  simp only [settings, Function.comp_def, PMF.map_comp]
  rfl

theorem signing_rejected (i : Nat) :
    ((Whole.measured (settings.initial i) (settings.terminal i) signingImage
      (Whole.input i) (signingProfile.fuel i)).map Prod.snd).map (Whole.wins i) =
      PMF.pure false := by
  rw [signing_joint]
  have reject {X : Type} (law : PMF X) : law.map (fun _ => false) = PMF.pure false :=
    PMF.map_const law false
  simp [settings, PMF.map_bind, PMF.map_comp, Function.comp_def, Whole.wins,
    Whole.pack, signedRound,
    Whole.encodeHistory, Machine.FiniteBitEncoding.decode_encode, reject, PMF.bind_const]

/-- The compression port reaches the actual hash service on every run.
There is one retained table entry and one backend call before verification. -/
theorem compression_joint (i : Nat) :
    (Whole.measured (settings.initial i) (settings.terminal i) compressionImage
      (Whole.input i) (compressionProfile.fuel i)).map Prod.snd =
      (keygen i).bind fun k =>
        (RandomOracle.oracle ([] : ROM i i) []).bind fun r =>
          (tag RandomOracle.oracle k r.1 []).map fun t =>
            some (Whole.pack ⟨k, compressedRound i r, t.1, t.2⟩) := by
  erw [← compression_code, Whole.emitted_joint, MergeJoint.jointGame, PMF.map_bind]
  congr 1
  funext k
  have h := compression_history i k
  change MergeJoint.history RandomOracle.oracle k (settings.initial i) (settings.terminal i)
      [] [] [] (compression i).val = _ at h
  erw [h, PMF.bind_map, PMF.map_bind]
  simp only [settings, Function.comp_def, PMF.map_comp]
  rfl

/-- Pointwise version at the physical frame. It identifies the one
public request, the retained table, the one lower hash call and the
resource bounds on the same sample as the verification. -/
theorem compression_per_run (i : Nat) (sample : Whole.Sample i i)
    (hs : sample ∈ (Whole.measured (settings.initial i) (settings.terminal i)
      compressionImage (Whole.input i) (compressionProfile.fuel i)).support) :
    ∃ (f : Whole.Completed i i (ROM i i)) (j : MergeJoint.Joint i i (ROM i i)),
      sample = (some f, some (Whole.pack j)) ∧ f.toObservation = (Whole.pack j).prior ∧
      f.rounds = [((Whole.queryWire (.inr (ServiceCaller.compressionInput i)),
        j.prior.result.2.toList), [(.inl [], j.prior.result.2)])] ∧
      f.state.1 = [(ServiceCaller.compressionInput i, j.prior.result.2)] ∧
      f.calls = [(.inl [], j.prior.result.2)] ∧
      f.time + 1 ≤ Whole.duration compressionProfile i ∧
      Whole.footprint (s := settings) compressionImage i f j ≤
        Whole.storage compressionProfile compressionImage i := by
  obtain ⟨f, j, rfl, prior, _, time, storage, _⟩ := compression_bounds i sample hs
  have hv : some (Whole.pack j) ∈ ((Whole.measured (settings.initial i) (settings.terminal i)
      compressionImage (Whole.input i) (compressionProfile.fuel i)).map Prod.snd).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨_, hs, rfl⟩
  erw [compression_joint, PMF.mem_support_bind_iff] at hv
  obtain ⟨k, _, hr⟩ := hv
  erw [PMF.mem_support_bind_iff] at hr
  obtain ⟨r, _, ht⟩ := hr
  erw [PMF.mem_support_map_iff] at ht
  obtain ⟨t, _, he⟩ := ht
  have eq := Whole.pack_injective (Option.some.inj he)
  subst j
  refine ⟨f, _, rfl, prior, ?_, ?_, ?_, time, storage⟩
  all_goals rw [prior]; rfl

theorem compression_emitted :
    ((Whole.certified compressionProfile growth).runWitnesses Whole.Logic.proof compression
      (CryptoLogic.General.Backends.Interactive.runtimeWitness compressionWitness)).map
        CryptoLogic.General.CertifiedOutput.emitted =
    [(0, ⟨CryptoLogic.General.Backends.Kind.interactive, compressionImage⟩)] :=
  Whole.Logic.emitted (Whole.wholeReduction compressionProfile)
    (Whole.compiler_eq compressionProfile)
    (Whole.loss_of_growth settings growth) compression compressionWitness

theorem compression_secure :
    Negligible (fun i => eventProb (Whole.Source.game
      (Foundation.Hash.realWorld (settings.initial i) (settings.terminal i)) []
      i ServiceCaller.compressionCaller (Whole.input i) (compressionProfile.fuel i))
        (· = true)) := by
  have eq : (fun i => eventProb (Whole.Source.game
      (Foundation.Hash.realWorld (settings.initial i) (settings.terminal i)) []
      i ServiceCaller.compressionCaller (Whole.input i) (compressionProfile.fuel i)) (· = true)) =
      advantageProfile (Whole.source settings) Whole.family compression :=
    funext fun i => congrArg (fun law => eventProb law (· = true)) (compressionWitness.realizes.2 i)
  rw [eq]
  exact Whole.certified_secure compressionProfile growth growth.digest compression
    compressionWitness.admissible

theorem compression_resources :
    encoded compressionImage = encoded ServiceCaller.compressionCaller + 26 ∧
    PolynomiallyBounded (Whole.inputLength settings) ∧
      PolynomiallyBounded (Whole.queries settings) ∧
    PolynomiallyBounded (Whole.duration compressionProfile) ∧
    PolynomiallyBounded (Whole.storage compressionProfile compressionImage) ∧
    ∀ i, Whole.MeasuredWithin compressionProfile compressionImage i :=
  Whole.resources compressionProfile growth compressionWitness

end OtherPorts

end Foundation.Examples.SecretPrefixMACWholeReduction
