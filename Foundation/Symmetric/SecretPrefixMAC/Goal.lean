module

public import Foundation.Crypto.Semantics.Security.Reduction
public import Foundation.Symmetric.SecretPrefixMAC.MergeJointTrace
public import Foundation.Symmetric.SecretPrefixMAC.PublicSecurity
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Parameterized goals for public and random-oracle MAC games

The public and ROM games as parameterized security goals. Syntactic
query budgets are part of the adversary types. Out-of-domain results
remain admissible and are rejected by the verifier. Concrete transport,
asymptotic loss, and realization by a machine are separate obligations.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle Foundation.Probability Filter
open scoped ENNReal

structure Settings where
  κ : Nat → Nat
  n : Nat → Nat
  initial : ∀ i, Bits (n i)
  terminal : ∀ i, Bits (κ i)
  hashLength : Nat → Nat
  messageLength : Nat → Nat
  messageLimit : Nat → Nat
  qH : Nat → Nat
  qT : Nat → Nat
  qC : Nat → Nat
  blockLimit : Nat → Nat
  positive : ∀ i, 1 ≤ blockLimit i
  hashBlocks : ∀ i, hashLength i + 1 ≤ blockLimit i
  signBlocks : ∀ i, messageLength i + 2 ≤ blockLimit i
  finalBlocks : ∀ i, messageLimit i + 2 ≤ blockLimit i

variable (s : Settings)

abbrev SourceAttack (i : Nat) :=
  {p : PublicAttack (s.κ i) (s.n i) //
    PublicBudget (s.hashLength i) (s.messageLength i) p (s.qH i) (s.qT i) (s.qC i)}

abbrev TargetAttack (i : Nat) :=
  {p : Attack (s.κ i) (s.n i) //
    Budget (max (s.hashLength i) (s.qC i)) (s.messageLength i) p (s.qH i + s.qC i) (s.qT i)}

def merge (i : Nat) (p : SourceAttack s i) : TargetAttack s i :=
  ⟨mergeAttack (s.initial i) (s.terminal i) [] p.val,
    p.property.merged_from_empty (s.initial i) (s.terminal i)⟩

theorem merge_val (i : Nat) (p : SourceAttack s i) :
    (merge s i p).val = mergeAttack (s.initial i) (s.terminal i) [] p.val := rfl

noncomputable def source : CryptoGoal where
  Instance _ := Unit
  Adversary i _ := SourceAttack s i
  advantage i _ p := eventProb
    (publicConstructedGame (s.initial i) (s.terminal i) (s.messageLimit i) p.val) (· = true)

noncomputable def target : CryptoGoal where
  Instance _ := Unit
  Adversary i _ := TargetAttack s i
  advantage i _ p := eventProb (romGame (s.messageLimit i) p.val) (· = true)

abbrev family : Nat → Unit := fun _ => ()

def queries (i : Nat) := s.qH i + s.qT i + s.qC i + 1

def expanded (i : Nat) := queries s i * s.blockLimit i

def errorFactor (i : Nat) :=
  let Q := expanded s i
  Q * (Q + 1) + (2 * Q * (Q + 1) + queries s i * Q)

noncomputable def error (i : Nat) : ℝ≥0∞ :=
  (errorFactor s i : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s.n i)⁻¹

noncomputable def loss : AdvantageBound where
  eval i x := x + error s i
  monotone _ _ _ h := add_le_add h le_rfl

/-- Keep the ROM advantage of this very program. The common law of the
public and merged executions identifies the ideal side of the gap. -/
theorem advantage_gap (i : Nat) (p : SourceAttack s i) :
    probabilityGap ((source s).advantage i () p)
      ((target s).advantage i () (merge s i p)) ≤ error s i := by
  have bound := p.property.distinguisher_bound (s.messageLimit i) (s.blockLimit i)
    (s.positive i) (s.hashBlocks i) (s.signBlocks i) (s.finalBlocks i)
  have gap := Foundation.Hash.candidate_gap_bound bound (s.initial i) (s.terminal i)
    (List.finRange (expanded s i)) (List.nodup_finRange _) (by simp [expanded, queries])
    (s.initial i) (fun result => result = true)
  change probabilityGap
    (eventProb (publicGame (Foundation.Hash.realWorld (s.initial i) (s.terminal i))
      [] (s.messageLimit i) p.val) (· = true))
    (eventProb (game RandomOracle.oracle [] (s.messageLimit i)
      (mergeAttack (s.initial i) (s.terminal i) [] p.val)) (· = true)) ≤ _
  rw [MergeJoint.success, ← publicDistinguisher_run, ← publicDistinguisher_run]
  erw [Fintype.card_fin] at gap
  simpa [eventProb_map, error, errorFactor, expanded, queries, Bits,
    Fintype.card_fun] using! gap

theorem advantage_le (i : Nat) (p : SourceAttack s i) :
    (source s).advantage i () p ≤ (target s).advantage i () (merge s i p) + error s i := by
  rw [add_comm]
  exact tsub_le_iff_right.mp ((le_max_left _ _).trans (advantage_gap s i p))

noncomputable def reduction : Reduction (source s) (target s) where
  mapInstance := id
  reduce := fun {i} _ p => merge s i p
  loss := loss s
  advantage_le := fun {i} _ p => advantage_le s i p

theorem reduce_val (i : Nat) (p : SourceAttack s i) :
    ((reduction s).reduce (n := i) () p).val =
      mergeAttack (s.initial i) (s.terminal i) [] p.val := rfl

theorem loss_negligible (he : Negligible (error s)) : (loss s).PreservesNegligible :=
  fun _ h => h.add he

/-- Transport for any pair of admissibility classes. The two concrete
query budgets are already enforced by their respective subtypes. -/
theorem bounded {C : AdversaryClass (source s)} {D : AdversaryClass (target s)}
    (preserves : (reduction s).PreservesAdmissibility C D)
    {ε : Nat → ℝ≥0∞} (h : BoundedByOnWithin (target s) D family ε) :
    BoundedByOnWithin (source s) C family (fun i => ε i + error s i) :=
  (reduction s).boundedOnWithin family preserves h

theorem secure {C : AdversaryClass (source s)} {D : AdversaryClass (target s)}
    (preserves : (reduction s).PreservesAdmissibility C D)
    (he : Negligible (error s)) (h : SecureOnWithin (target s) D family) :
    SecureOnWithin (source s) C family :=
  (reduction s).secureOnWithin C D family preserves (loss_negligible s he) h

noncomputable def romBound (i : Nat) : ℝ≥0∞ :=
  ((s.qH i + s.qC i : Nat) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ s.κ i)⁻¹ + ((2 : ℝ≥0∞) ^ s.n i)⁻¹

theorem rom_bounded : BoundedByOnWithin (target s) (.all _) family (romBound s) :=
  fun A _ i => rom_security_bits (s.messageLimit i) (A i).val (A i).property

theorem concrete (C : AdversaryClass (source s)) :
    BoundedByOnWithin (source s) C family (fun i => romBound s i + error s i) :=
  bounded s ((reduction s).preservesAdmissibility_allTarget C) (rom_bounded s)

/-- An arbitrary result is syntactically admissible, including oversized
messages. The original games still perform their final verification. -/
def immediate (i : Nat) (m : Message (s.κ i)) (t : Tag (s.n i)) : SourceAttack s i :=
  ⟨.done (m, t), .done _ _ _ _⟩

theorem oversized_result (i : Nat) (m : Message (s.κ i)) (t : Tag (s.n i))
    (h : s.messageLimit i < m.length) :
    (source s).advantage i () (immediate s i m t) = 0 ∧
    (target s).advantage i () (merge s i (immediate s i m t)) = 0 := by
  have rejected : decide (m.length ≤ s.messageLimit i) = false :=
    decide_eq_false (Nat.not_le_of_lt h)
  have constant {A : Type} (μ : PMF A) : μ.map (fun _ => false) = PMF.pure false :=
    PMF.map_const μ false
  change eventProb (publicConstructedGame (s.initial i) (s.terminal i) (s.messageLimit i)
    (.done (m, t))) (· = true) = 0 ∧
    eventProb (romGame (s.messageLimit i) (.done (m, t))) (· = true) = 0
  simp only [publicConstructedGame, publicGame, romGame, game, Program.run,
    PMF.pure_bind, rejected, Bool.and_false, constant, PMF.bind_const]
  simp [eventProb]

/-- Only the digest width enters the simulation error. The key width is
needed separately for the ROM bound. -/
structure Growth : Prop where
  hashes : PolynomiallyBounded s.qH
  signatures : PolynomiallyBounded s.qT
  compressions : PolynomiallyBounded s.qC
  blocks : PolynomiallyBounded s.blockLimit
  digest : ∀ᶠ i in atTop, i ≤ s.n i

theorem inverse_negligible {width : Nat → Nat} (h : ∀ᶠ i in atTop, i ≤ width i) :
    Negligible (fun i => ((2 : ℝ≥0∞) ^ width i)⁻¹) := by
  intro k
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (k + 1) (by norm_num : (1 : ℝ) < 2)
  have he := (ht.comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h, he] with i hi he
  change ((i + 1 : Nat) : ℝ) ^ (k + 1) / (2 : ℝ) ^ (i + 1) < 1 / 2 at he
  have hr := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (i + 1))).mp he
  rw [pow_succ (2 : ℝ) i, mul_comm ((2 : ℝ) ^ i), ← mul_assoc, one_div,
    inv_mul_cancel₀ (by norm_num),
    one_mul] at hr
  have hn : (i + 1) ^ (k + 1) ≤ 2 ^ i := by exact_mod_cast hr.le
  rw [invPoly, ENNReal.inv_le_inv]
  exact_mod_cast hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hi)

theorem errorFactor_polynomial (h : Growth s) : PolynomiallyBounded (errorFactor s) := by
  have calls : PolynomiallyBounded (queries s) :=
    ((h.hashes.add h.signatures).add h.compressions).add (PolynomiallyBounded.const 1)
  have Q : PolynomiallyBounded (expanded s) := calls.mul h.blocks
  have next := Q.add (PolynomiallyBounded.const 1)
  exact (Q.mul next).add ((((PolynomiallyBounded.const 2).mul Q).mul next).add (calls.mul Q))

theorem error_negligible (h : Growth s) : Negligible (error s) :=
  (inverse_negligible h.digest).mul_polynomial (errorFactor_polynomial s h)

theorem loss_of_growth (h : Growth s) : (loss s).PreservesNegligible :=
  loss_negligible s (error_negligible s h)

theorem rom_negligible (h : Growth s) (hk : ∀ᶠ i in atTop, i ≤ s.κ i) :
    Negligible (romBound s) :=
  ((inverse_negligible hk).mul_polynomial (h.hashes.add h.compressions)).add
    (inverse_negligible h.digest)

theorem secure_of_growth (C : AdversaryClass (source s)) (h : Growth s)
    (hk : ∀ᶠ i in atTop, i ≤ s.κ i) : SecureOnWithin (source s) C family :=
  secure s ((reduction s).preservesAdmissibility_allTarget C) (error_negligible s h)
    (SecureOnWithin.of_boundedBy (rom_bounded s) (rom_negligible s h hk))

end Foundation.Symmetric.SecretPrefixMAC.Whole
