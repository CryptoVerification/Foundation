module

public import Foundation.Crypto.Semantics.Asymptotic.PolynomiallyBounded
public import Foundation.Crypto.Semantics.VectorEncoding
public import Foundation.Machine.ListEncoding
public import Foundation.Oracle.Stopping
public import Foundation.Symmetric.SecretPrefixMAC.MergeJointTrace

/-!
# Encoding the state of the secret-prefix MAC runtime

A structural encoding of the entire common execution record. The two
random-oracle tables are charged separately, as are the saved compression
table, signed messages, public rounds and their actual backend subtraces.
The caller supplies a length bound on the final submitted message.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.MergeJoint.Storage
open CryptoOracle Foundation.Probability Machine

abbrev ROM (κ n : Nat) := RandomOracle.Table (Message κ) (Tag n)
abbrev State (κ n : Nat) := ROM κ n × List (Message κ)
abbrev Entry (κ n : Nat) := Foundation.Hash.CompressionInput (Bits κ) (Bits n)
abbrev ServiceResult (κ n : Nat) :=
  Outcome (Request κ) (Tag n) (Table κ n × Tag n) (State κ n)

def word (width : Nat) : FiniteBitEncoding (Bits width) where
  encode := (Foundation.Encoding.vector Bool width).encode
  decode := (Foundation.Encoding.vector Bool width).decode
  decode_encode := (Foundation.Encoding.vector Bool width).roundtrip

def messageEncoding (κ : Nat) := (word κ).list
def answerEncoding (κ n : Nat) := (messageEncoding κ).prod (word n)
def romEncoding (κ n : Nat) := (answerEncoding κ n).list
def signedEncoding (κ : Nat) := (messageEncoding κ).list
def inputEncoding (κ n : Nat) := (word n).prod (FiniteBitEncoding.bool.prod (word κ))
def tableEncoding (κ n : Nat) := ((inputEncoding κ n).prod (word n)).list
def requestEncoding (κ : Nat) := (messageEncoding κ).sum (messageEncoding κ)
def publicEncoding (κ n : Nat) := (requestEncoding κ).sum (inputEncoding κ n)
def backendEncoding (κ n : Nat) := ((requestEncoding κ).prod (word n)).list
def roundEncoding (κ n : Nat) :=
  ((publicEncoding κ n).prod (word n)).prod (backendEncoding κ n)

def historyEncoding (κ n : Nat) : FiniteBitEncoding (History κ n (ROM κ n)) :=
  ((answerEncoding κ n).prod ((tableEncoding κ n).prod
    (((romEncoding κ n).prod (signedEncoding κ)).prod (roundEncoding κ n).list))).retract
    (fun h => (h.result, h.saved, h.state, h.rounds))
    (fun d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2⟩) (by intro h; rfl)

def jointEncoding (κ n : Nat) : FiniteBitEncoding (Joint κ n (ROM κ n)) :=
  ((word κ).prod ((historyEncoding κ n).prod ((romEncoding κ n).prod (word n)))).retract
    (fun j => (j.key, j.prior, j.final, j.reply))
    (fun d => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2⟩) (by intro j; rfl)

variable {κ n : Nat}

theorem roundtrip (j : Joint κ n (ROM κ n)) :
    (jointEncoding κ n).decode ((jointEncoding κ n).encode j) = some j :=
  (jointEncoding κ n).decode_encode _

theorem word_length (k : Nat) (x : Bits k) : ((word k).encode x).length = k := List.length_ofFn

theorem message_length (m : Message κ) :
    ((messageEncoding κ).encode m).length = (2 * κ + 2) * m.length + 1 := by
  induction m with
  | nil => rfl
  | cons x xs ih =>
    unfold messageEncoding at ih ⊢
    rw [FiniteBitEncoding.list_encode_cons_length, word_length, ih, List.length_cons,
      Nat.mul_succ]
    omega

/-- Bound one message in blocks, allowing space for tags and digest bits. -/
def unitSize (κ n cap : Nat) := (2 * κ + 2) * cap + κ + n + 10

theorem message_le {cap : Nat} (m : Message κ) (h : m.length ≤ cap) (n : Nat) :
    ((messageEncoding κ).encode m).length ≤ unitSize κ n cap := by
  rw [message_length]
  have hm := Nat.mul_le_mul_left (2 * κ + 2) h
  unfold unitSize
  omega

theorem answer_le {cap : Nat} (m : Message κ) (t : Tag n) (h : m.length ≤ cap) :
    ((answerEncoding κ n).encode (m, t)).length ≤ 4 * unitSize κ n cap := by
  have hm := message_le m h n
  rw [answerEncoding, FiniteBitEncoding.prod_encode_length, word_length]
  unfold unitSize at *
  omega

theorem input_le (q : Entry κ n) (cap : Nat) :
    ((inputEncoding κ n).encode q).length ≤ 5 * unitSize κ n cap := by
  rcases q with ⟨d, b, x⟩
  simp only [inputEncoding, FiniteBitEncoding.prod_encode_length, word_length,
    FiniteBitEncoding.bool, List.length_singleton]
  unfold unitSize
  omega

def Fits (cap : Nat) : Request κ → Prop
  | .inl m => m.length ≤ cap
  | .inr m => m.length + 1 ≤ cap

def PublicFits (cap : Nat) : PublicRequest κ n → Prop
  | .inl req => Fits cap req
  | .inr _ => True

def BlockFits (cap : Nat) (events : List (Request κ × Tag n)) : Prop :=
  events = [] ∨ ∃ q t, events = [(q, t)] ∧ Fits cap q

theorem request_le {cap : Nat} {q : Request κ} (h : Fits cap q) (n : Nat) :
    ((requestEncoding κ).encode q).length ≤ 2 * unitSize κ n cap := by
  cases q with
  | inl m =>
    have hm := message_le m h n
    rw [requestEncoding, FiniteBitEncoding.sum_encode_inl_length]
    unfold unitSize at *
    omega
  | inr m =>
    change m.length + 1 ≤ cap at h
    have hm := message_le m ((Nat.le_succ _).trans h) n
    rw [requestEncoding, FiniteBitEncoding.sum_encode_inr_length]
    unfold unitSize at *
    omega

theorem public_le {cap : Nat} {q : PublicRequest κ n} (h : PublicFits cap q) :
    ((publicEncoding κ n).encode q).length ≤ 6 * unitSize κ n cap := by
  cases q with
  | inl req =>
    have hm := request_le (q := req) (cap := cap) h n
    rw [publicEncoding, FiniteBitEncoding.sum_encode_inl_length]
    unfold unitSize at *
    omega
  | inr q =>
    have hi := input_le q cap
    rw [publicEncoding, FiniteBitEncoding.sum_encode_inr_length]
    unfold unitSize at *
    omega

theorem block_le {cap : Nat} {events : List (Request κ × Tag n)} (h : BlockFits cap events) :
    ((backendEncoding κ n).encode events).length ≤ 15 * unitSize κ n cap := by
  rcases h with rfl | ⟨q, t, rfl, hq⟩
  · change 1 ≤ _
    unfold unitSize
    omega
  · have hq' := request_le hq n
    rw [backendEncoding, FiniteBitEncoding.list_encode_cons_length,
      FiniteBitEncoding.prod_encode_length, word_length]
    change 2 * (2 * ((requestEncoding κ).encode q).length + 1 + n) + 2 + 1 ≤ _
    unfold unitSize at *
    omega

theorem round_le {cap : Nat} {q : PublicRequest κ n} {events : List (Request κ × Tag n)}
    (h : PublicFits cap q) (hs : BlockFits cap events) (t : Tag n) :
    2 * ((roundEncoding κ n).encode ((q, t), events)).length + 2 ≤ 90 * unitSize κ n cap := by
  have hp := public_le h
  have he := block_le hs
  rw [roundEncoding, FiniteBitEncoding.prod_encode_length,
    FiniteBitEncoding.prod_encode_length, word_length]
  unfold unitSize at *
  omega

def romSize (rom : ROM κ n) := ((romEncoding κ n).encode rom).length
def signedSize (signed : List (Message κ)) := ((signedEncoding κ).encode signed).length
def tableSize (table : Table κ n) := ((tableEncoding κ n).encode table).length

/-- Old entries are retained literally, so every earlier table costs at
most the table after a sequence of insertions. -/
theorem romSize_append (added old : ROM κ n) : romSize old ≤ romSize (added ++ old) := by
  induction added with
  | nil => exact le_rfl
  | cons e rest ih =>
    unfold romSize romEncoding at ih ⊢
    rw [List.cons_append, FiniteBitEncoding.list_encode_cons_length]
    exact ih.trans (Nat.le_add_left _ _)

local instance {κ : Nat} : BEq (Message κ) := instBEqOfDecidableEq

theorem rom_step (rom : ROM κ n) (m : Message κ) (result : ROM κ n × Tag n)
    (h : result ∈ (RandomOracle.oracle rom m).support) {cap : Nat} (hm : m.length ≤ cap) :
    romSize rom ≤ romSize result.1 ∧
      romSize result.1 ≤ romSize rom + 10 * unitSize κ n cap := by
  obtain ⟨added, he⟩ := RandomOracle.step_table_extends rom m result h
  refine ⟨he.symm ▸ romSize_append added rom, ?_⟩
  cases found : rom.lookup m with
  | some t =>
    rw [RandomOracle.known _ _ _ found, PMF.mem_support_pure_iff] at h
    subst result
    exact Nat.le_add_right _ _
  | none =>
    rw [RandomOracle.fresh _ _ found, PMF.mem_support_map_iff] at h
    obtain ⟨t, _, rfl⟩ := h
    have he' := answer_le m t hm
    change romSize ((m, t) :: rom) ≤ _
    unfold romSize romEncoding
    rw [FiniteBitEncoding.list_encode_cons_length]
    unfold unitSize at *
    omega

theorem signed_step (signed : List (Message κ)) (m : Message κ) (n : Nat)
    {cap : Nat} (hm : m.length ≤ cap) :
    signedSize (m :: signed) ≤ signedSize signed + 4 * unitSize κ n cap := by
  have h := message_le m hm n
  unfold signedSize signedEncoding
  rw [FiniteBitEncoding.list_encode_cons_length]
  unfold unitSize at *
  omega

theorem table_step (table : Table κ n) (input : Entry κ n) (t : Tag n) (cap : Nat) :
    tableSize ((input, t)::table) ≤ tableSize table + 26 * unitSize κ n cap := by
  have h := input_le input cap
  unfold tableSize tableEncoding
  rw [FiniteBitEncoding.list_encode_cons_length, FiniteBitEncoding.prod_encode_length, word_length]
  unfold unitSize at *
  omega

def stateSize (s : State κ n) : Nat := romSize s.1 + signedSize s.2

theorem backend_step (key : Key κ) (st : State κ n) (q : Request κ) (answer : State κ n × Tag n)
    (ha : answer ∈ (oracle RandomOracle.oracle key st q).support) {cap : Nat} (hq : Fits cap q) :
    romSize st.1 ≤ romSize answer.1.1 ∧
      stateSize answer.1 ≤ stateSize st + 14 * unitSize κ n cap := by
  rcases st with ⟨rom, signed⟩
  cases q with
  | inl m =>
    rw [oracle, PMF.mem_support_map_iff] at ha
    obtain ⟨res, hr, rfl⟩ := ha
    have hs := rom_step rom m res hr (cap := cap) hq
    simp only [stateSize]
    omega
  | inr m =>
    rw [oracle, PMF.mem_support_map_iff] at ha
    obtain ⟨res, hr, rfl⟩ := ha
    have hs := rom_step rom (input key m) res hr (cap := cap) hq
    change m.length + 1 ≤ cap at hq
    have he := signed_step signed m n ((Nat.le_succ _).trans hq)
    simp only [stateSize]
    omega

theorem table_mono (table : Table κ n) (entry : Entry κ n) (t : Tag n) :
    tableSize table ≤ tableSize ((entry, t)::table) := by
  unfold tableSize tableEncoding
  rw [FiniteBitEncoding.list_encode_cons_length]
  exact Nat.le_add_left _ _

/-- One inlined public service. A compression miss may enlarge the
compression table and call the ROM once. -/
structure ServiceBound (cap : Nat) (table : Table κ n) (st : State κ n)
    (out : ServiceResult κ n) : Prop where
  entries : out.result.1.length ≤ table.length + 1
  compression : tableSize out.result.1 ≤ tableSize table + 26 * unitSize κ n cap
  monotone : romSize st.1 ≤ romSize out.state.1
  backend : stateSize out.state ≤ stateSize st + 14 * unitSize κ n cap
  block : BlockFits cap out.trace
  preserves : tableSize table ≤ tableSize out.result.1

theorem service (key : Key κ) (initial : Bits n) (terminal : Bits κ)
    (table : Table κ n) (st : State κ n) (q : PublicRequest κ n) (out : ServiceResult κ n)
    (ho : out ∈ ((mergeProcedure initial terminal table q).run
      (oracle RandomOracle.oracle key) st).support)
    {cap : Nat} (hTable : table.length ≤ cap) (hReq : PublicFits cap q) :
    ServiceBound cap table st out := by
  cases q with
  | inl req =>
    rw [mergeProcedure, Program.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    rw [Program.run, PMF.pure_map, PMF.mem_support_pure_iff] at ho
    subst out
    have h := backend_step key st req a ha (cap := cap) hReq
    exact ⟨Nat.le_succ _, Nat.le_add_right _ _, h.1, h.2,
      .inr ⟨req, a.2, rfl, hReq⟩, le_rfl⟩
  | inr entry =>
    cases cached : table.lookup entry with
    | some t =>
      simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached, Program.inline,
        Program.run, PMF.mem_support_pure_iff] at ho
      subst out
      exact ⟨Nat.le_succ _, Nat.le_add_right _ _, le_rfl, Nat.le_add_right _ _, .inl rfl, le_rfl⟩
    | none =>
      cases found : Foundation.Hash.terminalMessage initial terminal table entry with
      | some m =>
        simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached, found, Program.inline,
          simulatorROMHandler, Program.bind, Program.run, PMF.mem_support_bind_iff,
          PMF.pure_map, PMF.mem_support_pure_iff] at ho
        obtain ⟨a, ha, rfl⟩ := ho
        have hm : Fits cap (.inl m) :=
          (simulator_message_length initial terminal table entry m found).trans hTable
        have h := backend_step key st (.inl m) a ha hm
        exact ⟨le_rfl, table_step table entry a.2 cap, h.1, h.2, .inr ⟨_, _, rfl, hm⟩,
          table_mono table entry a.2⟩
      | none =>
        simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached, found, Program.inline,
          simulatorROMHandler, Program.sampleBitsWith_bind, Program.bind,
            Program.sampleBitsWith_run,
          Program.run, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
        obtain ⟨t, _, rfl⟩ := ho
        exact ⟨le_rfl, table_step table entry t cap, le_rfl, Nat.le_add_right _ _, .inl rfl,
          table_mono table entry t⟩

def retained (prior : History κ n (ROM κ n)) : Nat :=
  tableSize prior.saved + stateSize prior.state +
    ((roundEncoding κ n).list.encode prior.rounds).length

/-- Record the two views of every round and charge the actual private
state preserved between services. -/
def Scheduled (key : Key κ) (initial : Bits n) (terminal : Bits κ)
    (cap : Nat) (attack : PublicAttack κ n) (count : Nat) : Prop :=
  ∀ table (st : State κ n), table.length + count ≤ cap →
    ∀ out ∈ (history RandomOracle.oracle key initial terminal st.1 st.2 table attack).support,
      romSize st.1 ≤ romSize out.state.1 ∧
        retained out ≤ tableSize table + stateSize st + 1 + count * (130 * unitSize κ n cap)

private theorem scheduled_query (key : Key κ) (initial : Bits n) (terminal : Bits κ)
    {cap count : Nat} (req : PublicRequest κ n) (next : Tag n → PublicAttack κ n)
    (hReq : PublicFits cap req)
    (tail : ∀ response, Scheduled key initial terminal cap (next response) count) :
    Scheduled key initial terminal cap (.query req next) (count + 1) := by
  intro table st hc out ho
  rw [history, run, PMF.mem_support_bind_iff] at ho
  obtain ⟨first, hf, ho⟩ := ho
  obtain ⟨after, ha, rfl⟩ := (PMF.mem_support_map_iff ..).mp ho
  obtain ⟨he, ht, hm, hs, hb, _⟩ :=
    service key initial terminal table st req first hf (by omega) hReq
  obtain ⟨hmon, hsize⟩ :=
    tail first.result.2 first.result.1 first.state (by omega) after ha
  refine ⟨hm.trans hmon, ?_⟩
  have hr := round_le hReq hb first.result.2
  change tableSize after.saved + stateSize after.state +
    ((roundEncoding κ n).list.encode (((req, first.result.2),
          first.trace) :: after.rounds)).length ≤ _
  rw [FiniteBitEncoding.list_encode_cons_length, Nat.add_mul count 1, Nat.one_mul]
  unfold retained at hsize
  omega

theorem scheduled {lh lm qH qT qC cap : Nat} {attack : PublicAttack κ n}
    (budget : PublicBudget lh lm attack qH qT qC) (key : Key κ)
    (initial : Bits n) (terminal : Bits κ) (hl : lh ≤ cap) (hm : lm + 1 ≤ cap) :
    Scheduled key initial terminal cap attack (qH + qT + qC) := by
  induction budget with
  | done result qH qT qC =>
    intro table st hc out ho
    rw [history, run, PMF.mem_support_pure_iff] at ho
    subst out
    exact ⟨le_rfl, Nat.le_add_right _ _⟩
  | hash m next qH qT qC len _ ih =>
    rw [show qH + 1 + qT + qC = (qH + qT + qC) + 1 by omega]
    exact scheduled_query key initial terminal _ next (len.trans hl) ih
  | sign m next qH qT qC len _ ih =>
    rw [show qH + (qT + 1) + qC = (qH + qT + qC) + 1 by omega]
    exact scheduled_query key initial terminal _ next ((Nat.succ_le_succ len).trans hm) ih
  | compression entry next qH qT qC _ ih =>
    rw [show qH + qT + (qC + 1) = (qH + qT + qC) + 1 by omega]
    exact scheduled_query key initial terminal _ next trivial ih
  | coin next _ _ _ _ ih =>
    intro table st hc out ho
    rw [history, run, PMF.mem_support_bind_iff] at ho
    obtain ⟨bit, _, hb⟩ := ho
    exact ih bit table st hc out hb

/-- The final message has a separate parameter. Even a caller making no
queries may submit a long message. -/
def blockCap (lh lm qH qT qC b : Nat) := lh + lm + qH + qT + qC + b + 1

def bound (κ n lh lm qH qT qC b : Nat) : Nat :=
  let unit := unitSize κ n (blockCap lh lm qH qT qC b)
  10 * (4 + (qH + qT + qC) * (130 * unit)) + 39 * unit + 13

theorem joint_length (j : Joint κ n (ROM κ n)) :
    ((jointEncoding κ n).encode j).length ≤
      2 * κ + n + 4 * ((answerEncoding κ n).encode j.prior.result).length +
      8 * retained j.prior + 2 * romSize j.final + 13 := by
  rcases j with ⟨key, ⟨answer, saved, ⟨rom, signed⟩, rounds⟩, final, t⟩
  simp only [jointEncoding, historyEncoding, FiniteBitEncoding.retract_encode_length,
    FiniteBitEncoding.prod_encode_length, word_length, retained, stateSize,
    romSize, signedSize, tableSize]
  omega

/-- The last lookup extends the very same ROM as the preceding run,
even if the submitted message is longer than any signing request. -/
theorem verification_growth {b : Nat} {attack : PublicAttack κ n}
    (initial : Bits n) (terminal : Bits κ) (j : Joint κ n (ROM κ n))
    (hj : j ∈ (jointGame RandomOracle.oracle initial terminal [] [] attack).support)
    (hb : j.prior.result.1.length + 1 ≤ b) :
    romSize j.prior.state.1 ≤ romSize j.final ∧
      romSize j.final ≤ romSize j.prior.state.1 + 10 * unitSize κ n b :=
  rom_step j.prior.state.1 (input j.key j.prior.result.1) (j.final, j.reply)
    (joint_history RandomOracle.oracle initial terminal [] [] attack j hj).2 hb

theorem joint_bound {lh lm qH qT qC b : Nat} {attack : PublicAttack κ n}
    (budget : PublicBudget lh lm attack qH qT qC) (initial : Bits n) (terminal : Bits κ)
    (j : Joint κ n (ROM κ n))
    (hj : j ∈ (jointGame RandomOracle.oracle initial terminal [] [] attack).support)
    (hb : j.prior.result.1.length ≤ b) :
    ((jointEncoding κ n).encode j).length ≤ bound κ n lh lm qH qT qC b := by
  let cap := blockCap lh lm qH qT qC b
  have prior := (joint_history RandomOracle.oracle initial terminal [] [] attack j hj).1
  have schedule := scheduled budget j.key initial terminal (cap := cap)
    (by unfold cap blockCap; omega) (by unfold cap blockCap; omega)
  have priorSize : retained j.prior ≤ 4 + (qH + qT + qC) * (130 * unitSize κ n cap) :=
    (schedule [] ([], []) (by simp only [List.length_nil, cap, blockCap]; omega) _ prior).2
  have hlen : j.prior.result.1.length + 1 ≤ cap := by unfold cap blockCap; omega
  have ha : ((answerEncoding κ n).encode j.prior.result).length ≤ 4 * unitSize κ n cap :=
    answer_le _ _ ((Nat.le_succ _).trans hlen)
  have hf : romSize j.final ≤ romSize j.prior.state.1 + 10 * unitSize κ n cap :=
    (verification_growth initial terminal j hj hlen).2
  have hr : romSize j.prior.state.1 ≤ retained j.prior := by
    unfold retained stateSize
    omega
  apply (joint_length j).trans
  change _ ≤ 10 * (4 + (qH + qT + qC) * (130 * unitSize κ n cap)) + 39 * unitSize κ n cap + 13
  have hu : 2 * κ + n ≤ 3 * unitSize κ n cap := by unfold unitSize; omega
  omega

theorem bound_polynomial {κ n lh lm qH qT qC b : Nat → Nat}
    (hk : PolynomiallyBounded κ) (hn : PolynomiallyBounded n)
    (hlh : PolynomiallyBounded lh) (hlm : PolynomiallyBounded lm)
    (hh : PolynomiallyBounded qH) (ht : PolynomiallyBounded qT)
    (hc : PolynomiallyBounded qC) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun i => bound (κ i) (n i) (lh i) (lm i) (qH i) (qT i) (qC i) (b i)) := by
  have c := PolynomiallyBounded.const
  have cap := (((((hlh.add hlm).add hh).add ht).add hc).add hb).add (c 1)
  have unit := ((((((c 2).mul hk).add (c 2)).mul cap).add hk).add hn).add (c 10)
  have prior := (c 4).add (((hh.add ht).add hc).mul ((c 130).mul unit))
  exact (((c 10).mul prior).add ((c 39).mul unit)).add (c 13)

section Extension
variable {Q R A S : Type} (backend : Oracle Q R S) (size : S → Nat)
  (step : ∀ st req a, a ∈ (backend st req).support → size st ≤ size a.1)

include step

theorem run_mono (p : Program Q R A) (st : S)
    (out : Outcome Q R A S) (ho : out ∈ (p.run backend st).support) :
    size st ≤ size out.state := by
  induction p generalizing st out with
  | done x =>
    rw [Program.run, PMF.mem_support_pure_iff] at ho
    subst out
    exact le_rfl
  | coin k ih =>
    rw [Program.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨bit, _, hs⟩ := ho
    exact ih bit st _ hs
  | query q k ih =>
    rw [Program.run, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, hs⟩ := ho
    obtain ⟨tail, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    exact (step st q a ha).trans (ih a.2 a.1 tail ht)

/-- Complete the *same* supported prefix, preserving its responses and
bounding its actual state. No reconstruction of hidden state from a
transcript is needed. -/
theorem prefix_extend (p : Program Q R A) (st : S) (steps : Nat)
    (mid : Outcome Q R (Option Q) S)
    (hm : mid ∈ ((p.queryPrefix steps).run backend st).support) :
    ∃ out ∈ (p.run backend st).support,
      size mid.state ≤ size out.state ∧ mid.trace = out.trace.take steps := by
  induction p generalizing steps st mid with
  | done x =>
    rw [Program.queryPrefix, Program.run, PMF.mem_support_pure_iff] at hm
    subst mid
    exact ⟨⟨x, st, []⟩, by rw [Program.run, PMF.mem_support_pure_iff], le_rfl,
      List.take_nil.symm⟩
  | coin k ih =>
    rw [Program.queryPrefix, Program.run, PMF.mem_support_bind_iff] at hm
    obtain ⟨bit, hbit, hs⟩ := hm
    obtain ⟨out, ho, h⟩ := ih bit st steps mid hs
    refine ⟨out, ?_, h⟩
    rw [Program.run, PMF.mem_support_bind_iff]
    exact ⟨bit, hbit, ho⟩
  | query q k ih =>
    cases steps with
    | zero =>
      rw [Program.queryPrefix, Program.run, PMF.mem_support_pure_iff] at hm
      subst mid
      obtain ⟨out, ho⟩ := ((Program.query q k).run backend st).support_nonempty
      exact ⟨out, ho, run_mono backend size step _ _ _ ho, rfl⟩
    | succ steps =>
      rw [Program.queryPrefix, Program.run, PMF.mem_support_bind_iff] at hm
      obtain ⟨a, ha, hs⟩ := hm
      obtain ⟨tail, ht, rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
      obtain ⟨out, ho, hsize, htrace⟩ := ih a.2 a.1 steps tail ht
      refine ⟨{out with trace := (q, a.2)::out.trace}, ?_, hsize, ?_⟩
      · rw [Program.run, PMF.mem_support_bind_iff]
        exact ⟨a, ha, (PMF.mem_support_map_iff ..).mpr ⟨out, ho, rfl⟩⟩
      · simp only [List.take_succ_cons, htrace]

end Extension

theorem backend_mono (key : Key κ) (st : State κ n) (q : Request κ)
    (a : State κ n × Tag n) (ha : a ∈ (oracle RandomOracle.oracle key st q).support) :
    stateSize st ≤ stateSize a.1 := by
  rcases st with ⟨rom, signed⟩
  cases q with
  | inl m =>
    rw [oracle, PMF.mem_support_map_iff] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    exact Nat.add_le_add (rom_step rom m r hr le_rfl).1 le_rfl
  | inr m =>
    rw [oracle, PMF.mem_support_map_iff] at ha
    obtain ⟨r, hr, rfl⟩ := ha
    refine Nat.add_le_add (rom_step rom (input key m) r hr le_rfl).1 ?_
    change signedSize signed ≤ signedSize (m::signed)
    unfold signedSize signedEncoding
    rw [FiniteBitEncoding.list_encode_cons_length]
    exact Nat.le_add_left _ _

abbrev PublicState (κ n : Nat) := (Table κ n × ROM κ n) × List (Message κ)

def publicSize (st : PublicState κ n) : Nat := tableSize st.1.1 + stateSize (st.1.2, st.2)

theorem public_mono (key : Key κ) (initial : Bits n) (terminal : Bits κ)
    (st : PublicState κ n) (q : PublicRequest κ n) (a : PublicState κ n × Tag n)
    (ha : a ∈ (publicOracle ((Foundation.Hash.candidate initial terminal).world RandomOracle.oracle)
      key st q).support) : publicSize st ≤ publicSize a.1 := by
  rcases st with ⟨⟨table, rom⟩, signed⟩
  have supported : a ∈ ((Program.statefulOracle (mergeProcedure initial terminal)
      (oracle RandomOracle.oracle key) (table, rom, signed) q).map
      (fun r => (mergeState r.1, r.2))).support := by
    rw [mergeProcedure_step]
    exact ha
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).mp supported
  rw [Program.statefulOracle, PMF.mem_support_map_iff] at hr
  obtain ⟨o, ho, rfl⟩ := hr
  have hcap : ∃ cap, table.length ≤ cap ∧ PublicFits cap q := by
    rcases q with (m|m)|entry
    · exact ⟨table.length + m.length, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    · exact ⟨table.length + (m.length + 1), Nat.le_add_right _ _, Nat.le_add_left _ _⟩
    · exact ⟨table.length, le_rfl, trivial⟩
  obtain ⟨cap, ht, hq⟩ := hcap
  have h := service key initial terminal table (rom, signed) q o ho ht hq
  exact Nat.add_le_add h.preserves
    (run_mono _ stateSize (backend_mono key) _ _ _ ho)

private theorem append_le {A : Type} (e : FiniteBitEncoding A) (xs ys : List A) :
    (e.list.encode (xs ++ ys)).length ≤ (e.list.encode xs).length + (e.list.encode ys).length := by
  induction xs with
  | nil => exact Nat.le_add_left _ _
  | cons x xs ih =>
    rw [List.cons_append, FiniteBitEncoding.list_encode_cons_length,
      FiniteBitEncoding.list_encode_cons_length]
    omega

private theorem take_le {A : Type} (e : FiniteBitEncoding A) (xs : List A) (steps : Nat) :
    (e.list.encode (xs.take steps)).length ≤ (e.list.encode xs).length := by
  induction xs generalizing steps with
  | nil => rw [List.take_nil]
  | cons x xs ih =>
    cases steps with
    | zero =>
      rw [List.take_zero, FiniteBitEncoding.list_encode_cons_length]
      change 1 ≤ _
      omega
    | succ steps =>
      rw [List.take_succ_cons, FiniteBitEncoding.list_encode_cons_length,
        FiniteBitEncoding.list_encode_cons_length]
      exact Nat.add_le_add_left (ih steps) _

def publicTraceEncoding (κ n : Nat) := ((publicEncoding κ n).prod (word n)).list

theorem public_trace_le (rs : List (Round κ n)) :
    ((publicTraceEncoding κ n).encode (rs.map Prod.fst)).length ≤
      ((roundEncoding κ n).list.encode rs).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    unfold publicTraceEncoding at ih ⊢
    rcases r with ⟨call, events⟩
    simp only [List.map_cons, FiniteBitEncoding.list_encode_cons_length,
      roundEncoding, FiniteBitEncoding.prod_encode_length]
    unfold roundEncoding at ih
    omega

theorem backend_trace_le (rs : List (Round κ n)) :
    ((backendEncoding κ n).encode (rs.flatMap Prod.snd)).length ≤
      ((roundEncoding κ n).list.encode rs).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    rcases r with ⟨call, events⟩
    simp only [List.flatMap_cons, FiniteBitEncoding.list_encode_cons_length,
      roundEncoding, FiniteBitEncoding.prod_encode_length]
    apply (append_le _ _ _).trans
    unfold roundEncoding backendEncoding at ih
    unfold backendEncoding
    omega

def snapshotEncoding (κ n : Nat) :=
  ((romEncoding κ n).prod (signedEncoding κ)).prod (backendEncoding κ n)

def publicSnapshotEncoding (κ n : Nat) :=
  (((tableEncoding κ n).prod (romEncoding κ n)).prod (signedEncoding κ)).prod
    (publicTraceEncoding κ n)

theorem snapshot_length (st : State κ n) (trace : List (Request κ × Tag n)) :
    romSize st.1 ≤ ((snapshotEncoding κ n).encode (st, trace)).length ∧
    ((snapshotEncoding κ n).encode (st, trace)).length ≤
      4 * stateSize st + 3 + ((backendEncoding κ n).encode trace).length := by
  rcases st with ⟨rom, signed⟩
  simp only [snapshotEncoding, FiniteBitEncoding.prod_encode_length, stateSize, romSize, signedSize]
  omega

theorem public_snapshot_length (st : PublicState κ n) (trace : List (PublicRequest κ n × Tag n)) :
    romSize st.1.2 ≤ ((publicSnapshotEncoding κ n).encode (st, trace)).length ∧
    ((publicSnapshotEncoding κ n).encode (st, trace)).length ≤
      8 * publicSize st + 7 + ((publicTraceEncoding κ n).encode trace).length := by
  rcases st with ⟨⟨table, rom⟩, signed⟩
  simp only [publicSnapshotEncoding, FiniteBitEncoding.prod_encode_length,
    publicSize, stateSize, romSize, signedSize, tableSize]
  omega

section Prefix
variable {lh lm qH qT qC : Nat} {attack : PublicAttack κ n}
  (budget : PublicBudget lh lm attack qH qT qC) (key : Key κ)
  (initial : Bits n) (terminal : Bits κ) (steps : Nat)

include budget

theorem prior_bound (out : History κ n (ROM κ n))
    (ho : out ∈ (history RandomOracle.oracle key initial terminal [] [] [] attack).support) :
    8 * retained out + 7 ≤ bound κ n lh lm qH qT qC 0 := by
  let cap := blockCap lh lm qH qT qC 0
  have schedule := scheduled budget key initial terminal (cap := cap)
    (by unfold cap blockCap; omega) (by unfold cap blockCap; omega)
  have h : retained out ≤ 4 + (qH + qT + qC) * (130 * unitSize κ n cap) :=
    (schedule [] ([], []) (by simp only [List.length_nil, cap, blockCap]; omega) _ ho).2
  change _ ≤ 10 * (4 + (qH + qT + qC) * (130 * unitSize κ n cap)) + 39 * unitSize κ n cap + 13
  omega

/-- A cut after any number of *backend* calls, including calls made by
the simulator. The final submission need not have been constructed. -/
theorem prefix_bound
    (mid : Outcome (Request κ) (Tag n) (Option (Request κ)) (State κ n))
    (hm : mid ∈ (((mergeAttack initial terminal [] attack).queryPrefix steps).run
      (oracle RandomOracle.oracle key) ([], [])).support) :
    ((snapshotEncoding κ n).encode (mid.state, mid.trace)).length ≤
      bound κ n lh lm qH qT qC 0 := by
  obtain ⟨out, ho, hs, ht⟩ := prefix_extend _ stateSize (backend_mono key) _ _ steps mid hm
  rw [← history_compiled RandomOracle.oracle key initial terminal [] [] [] attack,
    PMF.mem_support_map_iff] at ho
  obtain ⟨prior, hp, rfl⟩ := ho
  have h := prior_bound budget key initial terminal prior hp
  have htrace : ((backendEncoding κ n).encode mid.trace).length ≤
      ((roundEncoding κ n).list.encode prior.rounds).length := by
    rw [ht]
    exact (take_le _ _ steps).trans (backend_trace_le prior.rounds)
  change stateSize mid.state ≤ stateSize prior.state at hs
  apply (snapshot_length _ _).2.trans
  unfold retained at h
  omega

/-- Independently cut at any public interaction. This charges the saved
compression table, hidden ROM, signed messages and public transcript. -/
theorem public_prefix_bound
    (mid : Outcome (PublicRequest κ n) (Tag n) (Option (PublicRequest κ n)) (PublicState κ n))
    (hm : mid ∈ ((attack.queryPrefix steps).run
      (publicOracle ((Foundation.Hash.candidate initial terminal).world RandomOracle.oracle)
        key) (([], []), [])).support) :
    ((publicSnapshotEncoding κ n).encode (mid.state, mid.trace)).length ≤
      bound κ n lh lm qH qT qC 0 := by
  obtain ⟨out, ho, hs, ht⟩ :=
    prefix_extend _ publicSize (public_mono key initial terminal) _ _ steps mid hm
  erw [← history_public RandomOracle.oracle key initial terminal [] [] [] attack,
    PMF.mem_support_map_iff] at ho
  obtain ⟨prior, hp, rfl⟩ := ho
  have h := prior_bound budget key initial terminal prior hp
  have htrace : ((publicTraceEncoding κ n).encode mid.trace).length ≤
      ((roundEncoding κ n).list.encode prior.rounds).length := by
    rw [ht]
    exact (take_le _ _ steps).trans (public_trace_le prior.rounds)
  change publicSize mid.state ≤ tableSize prior.saved + stateSize prior.state at hs
  apply (public_snapshot_length _ _).2.trans
  unfold retained at h
  omega

end Prefix

end Foundation.Symmetric.SecretPrefixMAC.MergeJoint.Storage
