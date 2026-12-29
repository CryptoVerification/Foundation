module

public import Foundation.CHK.Family
public import Foundation.CHK.PPT.Signing
public import Foundation.Crypto.Semantics.Asymptotic.PolynomiallyBounded

/-!
# Uniform polynomial time for the CHK reductions

One fixed program works at every parameter. The clock is analysis data and cannot be
inspected by the program. The component library has a separate polynomial clock.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability

/-- A polynomial worst-case time allowance per entry point. -/
structure Clock where
  /-- Transition allowance at each security parameter. -/
  time : Nat → Nat
  /-- A polynomial majorant for the allowances. -/
  poly : PolynomiallyBounded time

/-- The bound includes two stages, local cryptographic work and all frame management. -/
def Clock.compile (source localTime : Clock) : Clock where
  time n := budget (source.time n) (localTime.time n)
  poly := by
    have c := PolynomiallyBounded.const
    have h := ((c 4).mul localTime.poly).add (c 100)
    have k := (source.poly.mul (h.add (c 41))).add (c 50)
    exact (((c 2).mul k).add ((c 4).mul localTime.poly)).add (c 200)

/-- A pair of primitive families equipped with uniform implementations of their operations. -/
structure Suite where
  /-- Strong one-time signature instances. -/
  S : Nat → SignatureScheme ProbComp
  /-- IBE instances indexed by signature verification keys. -/
  I : ∀ n, IBE (S n).PublicKey (S n).Message
  /-- Encoding of the game interface at each parameter. -/
  layout : ∀ n, Layout (S n) (I n)
  /-- Fixed local programs shared across the family. -/
  library : Library
  /-- Common allowance per local operation. -/
  cost : Clock
  /-- Correctness and execution bounds for every primitive call. -/
  implements : ∀ n, ImplementsLibrary library (layout n) n (cost.time n)

/-- Admissibility on a fixed family requires one code and one polynomial clock.
The family equality keeps these representations scoped to their actual types. -/
def represented {G : CryptoGoal.{1}} {C : Type} (F : InstanceFamily G)
    (exec : AdversaryFamily G F → C → Clock → Prop) : AdversaryClass G where
  admissible B A := ∃ h : B = F, ∃ p t, exec (h ▸ A) p t

theorem represented_iff {G : CryptoGoal.{1}} {C : Type} {F : InstanceFamily G}
    (exec : AdversaryFamily G F → C → Clock → Prop) (A : AdversaryFamily G F) :
    (represented F exec).admissible F A ↔ ∃ p t, exec A p t :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

namespace Suite

variable (D : Suite)

/-- Two-stage IND-CCA2 strategies against this family. -/
abbrev Attack := AdversaryFamily INDCCA2 (family D.S D.I)
/-- Selective-ID strategies against the IBE component. -/
abbrev Reader := AdversaryFamily (selective D.S) D.I
/-- Strong one-time strategies against the signature component. -/
abbrev Signer := AdversaryFamily OneTime.strong D.S

/-- Uniform realization of both decryption-oracle stages. -/
def SourceRuns (A : D.Attack) (P : Stages) (T : Clock) : Prop :=
  ∀ n, Nonempty (Source (D.layout n) (A n) P n (T.time n))

/-- Uniform realization of all three selective-ID entry points. -/
def ExtractionRuns (A : D.Reader) (P : ExtractionCode) (T : Clock) : Prop :=
  ∀ n, Nonempty (Extraction (D.layout n) (A n) P n (T.time n))

/-- Uniform realization with at most one signing request. -/
def SigningRuns (A : D.Signer) (P : Stages) (T : Clock) : Prop :=
  ∀ n, Nonempty (Signing (D.layout n) (A n) P n (T.time n))

/-- IND-CCA2 strategies implemented in polynomial time. -/
noncomputable def cca := represented (G := INDCCA2) (family D.S D.I) D.SourceRuns
/-- Selective-ID strategies implemented in polynomial time. -/
noncomputable def ibe := represented (G := selective D.S) D.I D.ExtractionRuns
/-- Strong one-time strategies implemented in polynomial time. -/
noncomputable def ots := represented (G := OneTime.strong) D.S D.SigningRuns

variable {D} {A : D.Attack} {P : Stages} {T : Clock}

theorem SourceRuns.extraction (h : D.SourceRuns A P T) :
    D.ExtractionRuns (ibeFamily D.S D.I A) (compileIBE D.library P) (T.compile D.cost) :=
  fun n => (h n).map (PPT.extraction (D.implements n))

theorem SourceRuns.signing (h : D.SourceRuns A P T) :
    D.SigningRuns (signatureFamily D.S D.I A) (compileSignature D.library P) (T.compile D.cost) :=
  fun n => (h n).map (PPT.signing (D.implements n))

/-- The source time certificate also bounds the two decryption budgets. -/
theorem SourceRuns.queries (h : D.SourceRuns A P T) (n : Nat) :
    INDCCA2Adversary.Bounded (A n) (T.time n) (T.time n) := by
  obtain ⟨src⟩ := h n
  exact ⟨fun pk => (src.choose pk).bounded, fun s ct => (src.guess s ct).bounded⟩

variable (D)

/-- The resource obligation is a theorem for the uniform machine classes. -/
theorem preserves : Preserves D.S D.I D.cca D.ibe D.ots where
  ibe A ha := by
    obtain ⟨_, p, t, h⟩ := ha
    exact ⟨rfl, compileIBE D.library p, t.compile D.cost, SourceRuns.extraction h⟩
  signature A ha := by
    obtain ⟨_, p, t, h⟩ := ha
    exact ⟨rfl, compileSignature D.library p, t.compile D.cost, SourceRuns.signing h⟩

end Suite
end CHK.PPT
