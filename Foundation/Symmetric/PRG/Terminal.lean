module

public import Foundation.Symmetric.OneTimePad.Terminal
public import Foundation.Symmetric.PRG.Logic

/-!
# A terminal proof of single-challenge PRG encryption

A single-challenge proof with three premises. The middle premise is
first left open, then discharged by cutting in the fresh-pad equality.
The two outer premises require separately compiled reductions.
-/

@[expose] public section

open Crypto (Compiler)

namespace Foundation.Symmetric.Generator.Terminal

open Foundation.Probability Crypto.Terminal
open CryptoLogic.General CryptoLogic.General.Backends
open scoped ENNReal

inductive Goal where
  | encryption | prg | ideal

inductive Step where
  | hybrid | pad

def backend : Goal → Kind
  | .encryption | .ideal => .native
  | .prg => .masking

abbrev arity : Step → Nat
  | .hybrid => 3
  | .pad => 0

def conclusion : Step → Goal
  | .hybrid => .encryption
  | .pad => .ideal

def premise : (r : Step) → Fin (arity r) → Goal
  | .hybrid => Fin.cases .prg (Fin.cases .ideal (fun _ => .prg))
  | .pad => fun i => Fin.elim0 i

def compiler : ∀ r i, Compiler system (backend (conclusion r)) (backend (premise r i))
  | .hybrid => Fin.cases (.primitive (Primitive.mask false))
      (Fin.cases (Compiler.identity (K := system) Kind.native) (fun _ =>
          .primitive (Primitive.mask true)))
  | .pad => fun i => Fin.elim0 i

abbrev rules : Rules system backend := ⟨Step, arity, premise, conclusion, compiler⟩

abbrev openContext : rules.Ctx := ⟨2, Fin.cases Goal.prg (fun _ => Goal.ideal)⟩
abbrev context : rules.Ctx := ⟨1, fun _ => Goal.prg⟩

def hybrid : rules.Proof openContext .encryption :=
  Foundation.Logic.Derivation.cutRule (T := rules.syntaxOf) (Γ := openContext) Step.hybrid
    (Fin.cases (.hypothesis 0) (Fin.cases (.hypothesis 1) (fun _ => .hypothesis 0)))

def closeIdeal : ∀ i, rules.Proof context (openContext.claim i) :=
  Fin.cases (.hypothesis 0) (fun _ => rules.close Step.pad rfl)

def proof : rules.Proof context .encryption := hybrid.substitute closeIdeal

theorem run (code : Machine.Program) : Rules.run proof code =
    [(0, ⟨Kind.masking, (reductionPrograms code).1⟩),
     (0, ⟨Kind.masking, (reductionPrograms code).2⟩)] := by
  erw [Rules.run, proof, Rules.emit_substitute, hybrid, Foundation.Logic.Derivation.cutRule_eq,
    Rules.emit, collect_succ, collect_succ, collect_succ, collect_zero]
  rfl

theorem run_eq_logic (code : Machine.Program) :
    Rules.run proof code = Crypto.Proof.run Logic.proof code :=
  (run code).trans (Logic.run code).symm

/-- The exact terminal cannot provide a PRG assumption. -/
private def audit : Foundation.Logic.Model rules.syntaxOf where
  Carrier a := a = Goal.ideal
  operation r := by
    cases r with
    | hybrid =>
      exact fun hs => False.elim (by have h : Goal.prg = Goal.ideal := hs (0 : Fin 3); cases h)
    | pad => exact fun _ => rfl

theorem closed_iff (a : Goal) :
    Nonempty (rules.Proof (Foundation.Logic.Context.empty rules.syntaxOf) a) ↔ a = Goal.ideal := by
  constructor
  · rintro ⟨d⟩
    exact d.denote audit (fun i => Fin.elim0 i)
  · rintro rfl
    exact ⟨rules.close Step.pad rfl⟩

variable (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal)

noncomputable def experiment : (a : Goal) → Experiment system (backend a)
  | .encryption => ⟨prgNativeObject G time, F⟩
  | .prg => ⟨prgMaskingObject G (G.reductionTime time), F⟩
  | .ideal => OneTimePad.Terminal.experiment G.outputLength time F

noncomputable def outer (side : Bool) :
    Branch (experiment G time F .encryption) (experiment G time F .prg)
      (.primitive (Primitive.mask side)) :=
  Branch.certified (PRG.transform G time side) rfl rfl
    AdvantageBound.id AdvantageBound.id_preservesNegligible

/-- The public header, messages, challenge type and observer budget are
unchanged. The experiment supplying the challenge changes. -/
noncomputable def middle : Branch (experiment G time F .encryption) (experiment G time F .ideal)
    (Compiler.identity (K := system) Kind.native) where
  map p := ⟨p.1, PRG.nativeWitness (G := OneTimePad.Native.generator G.outputLength)
    (time := time) (F := F) ⟨p.2.code, p.2.executes, p.2.realizes⟩⟩
  code _ := rfl
  loss := AdvantageBound.id
  negligible := AdvantageBound.id_preservesNegligible

noncomputable def branches : ∀ r i,
    Branch (experiment G time F (conclusion r)) (experiment G time F (premise r i))
      (compiler r i)
  | .hybrid => Fin.cases (outer G time F false)
      (Fin.cases (middle G time F) (fun _ => outer G time F true))
  | .pad => fun i => Fin.elim0 i

/-- Convert the uniform challenge to the ideal encryption experiment without
assuming that the two ideal worlds already coincide. -/
theorem ideal_as_pad (n : Nat) (I : G.Messages n) (side : Bool) (A : G.Observer n) :
    (G.ideal n).bind (G.reduce I side A) =
      ((OneTimePad.Native.generator G.outputLength).ciphertext n (G.message I side)).bind A := by
  erw [Generator.ciphertext, PMF.bind_map]
  change (G.ideal n).bind _ = ((G.ideal n).map id).bind _
  rw [PMF.map_id]
  rfl

private theorem four_games (p q r s : ℝ≥0∞) :
    probabilityGap p s ≤ probabilityGap p q + (probabilityGap q r + probabilityGap s r) := by
  have h : probabilityGap r s = probabilityGap s r := max_comm _ _
  rw [← h]
  exact (probabilityGap.triangle p q s).trans
    (add_le_add le_rfl (probabilityGap.triangle q r s))

theorem hybrid_bound (n : Nat) (I : G.Messages n) (A : G.Observer n) :
    G.encryptionGoal.advantage n I A ≤
      G.prgGoal.advantage n I (G.reduce I false A) +
        ((OneTimePad.Native.generator G.outputLength).encryptionGoal.advantage n I A +
          G.prgGoal.advantage n I (G.reduce I true A)) := by
  change probabilityGap _ _ ≤ probabilityGap _ _ + (probabilityGap _ _ + probabilityGap _ _)
  rw [real_reduce, real_reduce, ideal_as_pad, ideal_as_pad]
  exact four_games _ _ _ _

noncomputable def interpretation : Semantics rules (experiment G time F) where
  branch := branches G time F
  terminal r h := by
    cases r with
    | pad => exact OneTimePad.Terminal.observation G.outputLength F
    | hybrid => contradiction
  positive r h := by
    cases r with
    | pad => exact (Nat.lt_irrefl 0 h).elim
    | hybrid =>
      intro p n
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      exact hybrid_bound G n (F n) (p.1 n)

noncomputable def realized : (interpretation G time F).Realized := by
  intro r h
  cases r with
  | pad => exact OneTimePad.Terminal.realization G.outputLength time F
  | hybrid => contradiction

theorem loss (ε : Fin 1 → Nat → ℝ≥0∞) (n : Nat) :
    (interpretation G time F).loss proof ε n = 2 * ε 0 n := by
  erw [proof, Semantics.loss_substitute, hybrid, Foundation.Logic.Derivation.cutRule_eq]
  unfold Semantics.loss
  erw [Foundation.Logic.Derivation.denote_eq_eval, Foundation.Logic.Derivation.eval]
  simp only [Semantics.lossModel]
  erw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change ε 0 n + ((interpretation G time F).loss
    (rules.close Step.pad rfl (Γ := context)) ε n + ε 0 n) = 2 * ε 0 n
  erw [Semantics.loss_close, zero_add, two_mul]

theorem bounded (ε : Nat → ℝ≥0∞)
    (h : BoundedByOnWithin G.prgGoal (G.challengeClass (G.reductionTime time)) F ε) :
    BoundedByOnWithin G.encryptionGoal (G.nativeClass time) F (fun n => 2 * ε n) := by
  intro A hA n
  have hb := (interpretation G time F).bounded proof (fun _ => ε) (fun _ => h) A hA n
  rw [loss] at hb
  exact hb

theorem secure (h : SecureOnWithin G.prgGoal (G.challengeClass (G.reductionTime time)) F) :
    SecureOnWithin G.encryptionGoal (G.nativeClass time) F :=
  (interpretation G time F).sound_cut hybrid closeIdeal (fun _ => h)

/-- Extraction retains two PRG witnesses and the actual observer packet
at the ideal world. The inlined terminal is absent from the compiler list. -/
theorem execution (p : (experiment G time F .encryption).Packet) :
    (interpretation G time F).outputs proof p =
      [⟨0, (outer G time F false).map p⟩, ⟨0, (outer G time F true).map p⟩] ∧
    (interpretation G time F).endpoints proof p =
      [⟨Step.pad, rfl, (middle G time F).map p⟩] ∧
    ∀ n, OneTimePad.Terminal.actual G.outputLength time F p.2.code false n =
      OneTimePad.Terminal.actual G.outputLength time F p.2.code true n :=
  ⟨rfl, rfl, (OneTimePad.Terminal.realization G.outputLength time F).equal
    ((middle G time F).map p)⟩

theorem loss_eq_logic (ε : Fin 1 → Nat → ℝ≥0∞) (n : Nat) :
    (interpretation G time F).loss proof ε n =
      ((Logic.interpretation G time F).loss Logic.proof).eval ε n :=
  (loss G time F ε n).trans (Logic.loss G time F ε n).symm

end Foundation.Symmetric.Generator.Terminal
