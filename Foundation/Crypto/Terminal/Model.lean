module

public import Foundation.Crypto.Bounds
public import Foundation.Crypto.Terminal.Rules
public import Foundation.Probability.Discrete
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Semantics of proofs with terminal rules

An empty family of reductions needs an exact observation theorem. Operational evidence for the
observation is a separate interface. Positive arity rules carry a certified transformation for
each premise and a bound for the sum of their individually transformed advantages.
-/

@[expose] public section

namespace Crypto.Terminal
open CryptoLogic

open Foundation.Probability
open scoped ENNReal
universe j r s a b p u v

/-- An information-theoretic terminal at one fixed public family and one
specified Boolean observation. This type has no machine or runtime field. -/
structure Exact (P : CryptoGoal.{u}) (F : InstanceFamily P) where
  /-- The Boolean observation distribution for a challenge bit at parameter `n`. -/
  observe : AdversaryFamily P F → Bool → Nat → PMF Bool
  /-- Advantage equals the gap between the probabilities of observing `true`. -/
  gap : ∀ A n, advantageProfile P F A n =
    probabilityGap (eventProb (observe A false n) (· = true))
      (eventProb (observe A true n) (· = true))
  /-- Both challenge bits induce the same observation distribution. -/
  equal : ∀ A n, observe A false n = observe A true n

namespace Exact

variable {P : CryptoGoal.{u}} {F : InstanceFamily P}

theorem zero (D : Exact P F) (A n) : advantageProfile P F A n = 0 := by
  rw [D.gap, D.equal]
  simp [probabilityGap]

theorem bounded (D : Exact P F) (C : AdversaryClass P) :
    BoundedByOnWithin P C F (fun _ => 0) :=
  fun A _ n => (D.zero A n).le

theorem secure (D : Exact P F) (C : AdversaryClass P) : SecureOnWithin P C F :=
  SecureOnWithin.of_boundedBy (D.bounded C) Negligible.zero

end Exact

-- The experiment retains both universes of its security object.
set_option linter.checkUnivs false in
/-- A machine security object evaluated on a fixed instance family. -/
structure Experiment (K : CodeSystem) (m : K.Machine) where
  /-- The goal together with its execution interface and adversary class. -/
  object : General.SecurityObject.{u, v} K m
  /-- The public instances fixed for this experiment. -/
  family : InstanceFamily object.goal

variable {K : CodeSystem}

namespace Experiment

variable {m : K.Machine} (X : Experiment.{u, v} K m)

/-- An adversary family together with a witness that realizes it in the experiment. -/
abbrev Packet := Σ A, X.object.Witness X.family A

/-- The advantage profile of the adversary carried by this packet. -/
abbrev advantage (p : X.Packet) := advantageProfile X.object.goal X.family p.1

/-- An actual implementation must return the prescribed observation, with
no missing outcomes, for each supplied execution witness. -/
structure Realization (D : Exact X.object.goal X.family) where
  /-- The machine's optional Boolean output for a program and resource certificate. -/
  actual : K.Code m → X.object.execution.Resources → Bool → Nat → PMF (Option Bool)
  /-- On a certified packet the output is always present and has the specified law. -/
  realizes : ∀ (p : X.Packet) b n,
    actual p.2.code p.2.resources b n = (D.observe p.1 b n).map some

theorem Realization.equal {X : Experiment.{u, v} K m} {D : Exact X.object.goal X.family}
    (E : X.Realization D) (p : X.Packet) (n : Nat) :
    E.actual p.2.code p.2.resources false n = E.actual p.2.code p.2.resources true n := by
  rw [E.realizes, E.realizes, D.equal]

end Experiment

/-- Every outgoing branch has a declared compiler and a loss function. -/
structure Branch {m n : K.Machine} (X : Experiment.{u, v} K m) (Y : Experiment.{u, v} K n)
    (c : Compiler K m n) where
  /-- Transform an adversary and its execution witness into a packet for the premise. -/
  map : X.Packet → Y.Packet
  /-- The premise packet contains exactly the output of compiler `c`. -/
  code : ∀ p, (map p).2.code = c.run p.2.code
  /-- Transform the bound contributed by this premise. -/
  loss : AdvantageBound
  /-- The branch loss preserves negligible advantage bounds. -/
  negligible : loss.PreservesNegligible

namespace Branch

variable {m n : K.Machine} {X : Experiment.{u, v} K m} {Y : Experiment.{u, v} K n}
  {c : Compiler K m n}

/-- Form a branch from a certified transformation with matching family, compiler and loss data. -/
def certified (t : General.CertifiedTransform X.object Y.object)
    (family : Y.family = t.transform.mapFamily X.family) (codeEq : t.compiler = c)
    (loss : AdvantageBound) (negligible : loss.PreservesNegligible) :
    Branch X Y c where
  map p := (t.mapWitness X.family p.1 p.2).reindex family.symm
  code p := by rw [General.SecurityObject.Witness.reindex_code, t.code_eq, codeEq]
  loss := loss
  negligible := negligible

private theorem reindex_advantage {Y : General.SecurityObject.{u, v} K n}
    {F G : InstanceFamily Y.goal} {A : AdversaryFamily Y.goal F}
    (W : Y.Witness F A) (h : F = G) :
    advantageProfile Y.goal G (W.reindex h).1 = advantageProfile Y.goal F A := by
  cases h
  rfl

theorem certified_advantage (t : General.CertifiedTransform X.object Y.object)
    (family : Y.family = t.transform.mapFamily X.family) (codeEq : t.compiler = c)
    (loss : AdvantageBound) (negligible : loss.PreservesNegligible) (p : X.Packet) :
    Y.advantage ((certified (X := X) (Y := Y) t family codeEq loss negligible).map p) =
      advantageProfile Y.object.goal (t.transform.mapFamily X.family)
        (t.transform.mapAdversaryFamily X.family p.1) :=
  reindex_advantage (t.mapWitness X.family p.1 p.2) family.symm

end Branch

variable {J : Type j} {m : J → K.Machine}

/-- Exact observations are required only at nullary rules. Nonempty rules
must justify their own quantitative inequality on the actual witnesses. -/
structure Semantics (R : Rules.{j, r} K m) (X : ∀ a, Experiment.{u, v} K (m a)) where
  /-- The certified transformation from a rule's conclusion to its selected premise. -/
  branch : ∀ r i, Branch (X (R.conclusion r)) (X (R.premise r i)) (R.compiler r i)
  /-- An observation experiment with identical laws for the two challenge bits. -/
  terminal : ∀ r, R.arity r = 0 →
    Exact (X (R.conclusion r)).object.goal (X (R.conclusion r)).family
  /-- For positive arity, the sum of the transformed premise advantages bounds the conclusion. -/
  positive : ∀ r, 0 < R.arity r → ∀ (p : (X (R.conclusion r)).Packet) n,
    (X (R.conclusion r)).advantage p n ≤
      ∑ i, (branch r i).loss.eval n ((X (R.premise r i)).advantage ((branch r i).map p) n)

namespace Semantics

variable {R : Rules.{j, r} K m} {X : ∀ a, Experiment.{u, v} K (m a)}
  (M : Semantics R X)

/-- This additional obligation upgrades a semantic terminal to a statement
about actual executions. -/
abbrev Realized :=
  ∀ r (h : R.arity r = 0), (X (R.conclusion r)).Realization (M.terminal r h)

/-- Interpret a union of two rule systems using the semantics for each summand. -/
def extend {S : Rules.{j, s} K m} (N : Semantics S X) : Semantics (R.extend S) X where
  branch := fun r => match r with | .inl a => M.branch a | .inr b => N.branch b
  terminal := fun r => match r with | .inl a => M.terminal a | .inr b => N.terminal b
  positive := by
    intro r
    cases r with
    | inl a => exact M.positive a
    | inr b => exact N.positive b

theorem step (r : R.Name) (p : (X (R.conclusion r)).Packet) (n : Nat) :
    (X (R.conclusion r)).advantage p n ≤
      ∑ i, (M.branch r i).loss.eval n
        ((X (R.premise r i)).advantage ((M.branch r i).map p) n) := by
  rcases Nat.eq_zero_or_pos (R.arity r) with h | h
  · exact ((M.terminal r h).zero p.1 n).le.trans zero_le
  · exact M.positive r h p n

private theorem negligible_sum {k : Nat} (f : Fin k → Nat → ℝ≥0∞)
    (h : ∀ i, Negligible (f i)) : Negligible (fun n => ∑ i, f i n) := by
  induction k with
  | zero => simpa using Negligible.zero
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (h 0).add (ih (fun i => f i.succ) (fun i => h i.succ))

/-- Interpret each judgment by security of its experiment on the specified family. -/
def securityModel : Foundation.Logic.Model R.syntaxOf where
  Carrier a := (X a).object.Secure (X a).family
  operation r hs := by
    intro A hA
    obtain ⟨W⟩ := (X (R.conclusion r)).object.witness_nonempty _ _ hA
    apply Negligible.mono (M.step r ⟨A, W⟩)
    apply negligible_sum (fun i n => (M.branch r i).loss.eval n
      ((X (R.premise r i)).advantage ((M.branch r i).map ⟨A, W⟩) n))
    exact fun i => (M.branch r i).negligible _ (hs i _ ((M.branch r i).map ⟨A, W⟩).2.admissible)

/-- Interpret rules as operations on advantage profiles, including the terminal case. -/
noncomputable def lossModel : Foundation.Logic.Model R.syntaxOf where
  Carrier _ := Nat → ℝ≥0∞
  operation r es n := ∑ i, (M.branch r i).loss.eval n (es i n)

variable {Γ Δ : R.Ctx} {a : J}

include M in
theorem sound (d : R.Proof Γ a)
    (h : ∀ i, (X (Γ.claim i)).object.Secure (X (Γ.claim i)).family) :
    (X a).object.Secure (X a).family :=
  (M.securityModel.semantics.map d.arrow (PLift.up h)).down 0

/-- Evaluate a proof's quantitative bound at the supplied hypothesis profiles. -/
noncomputable def loss (d : R.Proof Γ a) (ε : Fin Γ.length → Nat → ℝ≥0∞) : Nat → ℝ≥0∞ :=
  d.denote M.lossModel ε

theorem loss_substitute (d : R.Proof Γ a) (f : ∀ i, R.Proof Δ (Γ.claim i))
    (ε : Fin Δ.length → Nat → ℝ≥0∞) :
    M.loss (d.substitute f) ε = M.loss d (fun i => M.loss (f i) ε) :=
  d.eval_substitute M.lossModel ε f

theorem loss_close (r : R.Name) (h : R.arity r = 0) {Γ : R.Ctx}
    (ε : Fin Γ.length → Nat → ℝ≥0∞) : M.loss (R.close r h (Γ := Γ)) ε = fun _ => 0 := by
  funext n
  let _ : IsEmpty (Fin (R.arity r)) := by rw [h]; infer_instance
  rw [Rules.close, Foundation.Logic.Derivation.cutRule_eq]
  simp only [loss, Foundation.Logic.Derivation.denote_eq_eval, Foundation.Logic.Derivation.eval,
    lossModel, Finset.sum_of_isEmpty]

theorem bounded (d : R.Proof Γ a) (ε : Fin Γ.length → Nat → ℝ≥0∞)
    (h : ∀ i, (X (Γ.claim i)).object.Bounded (X (Γ.claim i)).family (ε i)) :
    (X a).object.Bounded (X a).family (M.loss d ε) := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun a d => (X a).object.Bounded (X a).family (M.loss d ε))
    (fun i => h i) (fun r children ih => ?_) d
  intro A hA n
  obtain ⟨W⟩ := (X (R.conclusion r)).object.witness_nonempty _ _ hA
  refine (M.step r ⟨A, W⟩ n).trans (Finset.sum_le_sum (fun i _ => ?_))
  exact (M.branch r i).loss.monotone n
    (ih i _ ((M.branch r i).map ⟨A, W⟩).2.admissible n)

theorem loss_negligible (d : R.Proof Γ a) (ε : Fin Γ.length → Nat → ℝ≥0∞)
    (h : ∀ i, Negligible (ε i)) : Negligible (M.loss d ε) := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun _ d => Negligible (M.loss d ε))
    (fun i => h i) (fun r children ih => ?_) d
  exact negligible_sum (fun i n => (M.branch r i).loss.eval n (M.loss (children i) ε n))
    (fun i => (M.branch r i).negligible _ (ih i))

include M in
theorem sound_cut (d : R.Proof Γ a) (f : ∀ i, R.Proof Δ (Γ.claim i))
    (h : ∀ i, (X (Δ.claim i)).object.Secure (X (Δ.claim i)).family) :
    (X a).object.Secure (X a).family := M.sound (d.substitute f) h

end Semantics
end Crypto.Terminal

/-! Interpretation of registered transport and branching rules. -/
namespace Crypto.Terminal
open CryptoLogic

open General
open scoped ENNReal
universe a b p u v

variable {K : CodeSystem} {L : Language.{a, b} K}
  {P : Params.{a, b, p} L} {S : Signature.{u, v} L} (M : Model P S)

/-- The experiment assigned to a claim by the model and its signature. -/
def interpreted (c : Claim P) : Experiment K (machine P c) :=
  ⟨S.interpret c.object, M.family c.family⟩

/-- Interpret a premise of an ordinary unary or binary rule as a certified branch. -/
def ordinaryBranch : ∀ r i, Branch (interpreted M ((ordinary P).conclusion r))
    (interpreted M ((ordinary P).premise r i)) ((ordinary P).compiler r i)
  | .transport e F => fun _ =>
    Branch.certified (e.eval S).toTransform (M.unary e F) (e.eval_compiler S)
      (e.eval S).reduction.loss (e.eval S).negligible
  | .binary e F => Fin.cases
    (Branch.certified (S.binary e).left (M.left e F) (S.left_compiler e)
      (S.binary e).leftLoss (S.binary e).leftNegligible)
    (fun _ => Branch.certified (S.binary e).right (M.right e F) (S.right_compiler e)
      (S.binary e).rightLoss (S.binary e).rightNegligible)

/-- The finite-arity semantics inherited from an ordinary cryptographic model. -/
def ordinarySemantics : Semantics (ordinary P) (interpreted M) where
  branch := ordinaryBranch M
  terminal r h := by cases r <;> contradiction
  positive r _ p n := by
    cases r with
    | transport e F =>
      rw [Fin.sum_univ_one]
      simp only [ordinaryBranch]
      erw [Branch.certified_advantage]
      exact (e.eval S).reduction.advantageProfile_le (M.family F) p.1 n
    | binary e F =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [ordinaryBranch, Fin.cases_zero, Fin.cases_succ]
      erw [Branch.certified_advantage, Branch.certified_advantage]
      · exact (S.binary e).advantage_le (M.family F) p.1 n
      · exact M.right e F
      · exact S.right_compiler e
      · exact M.left e F
      · exact S.left_compiler e

private theorem loss_cast {Γ : General.Context S} {X} {F G : InstanceFamily (S.interpret X).goal}
    (h : F = G) (tree : General.Tree S Γ X F) :
    (h ▸ tree : General.Tree S Γ X G).loss = tree.loss := by cases h; rfl

/-- The two semantics give identical losses at every environment, with
arbitrary, possibly nonlinear, registered loss functions. -/
theorem ordinary_loss {Γ : Crypto.Context P} {a : Claim P}
    (d : (ordinary P).Proof Γ a) (ε : Fin Γ.length → Nat → ℝ≥0∞) (n : Nat) :
    (ordinarySemantics M).loss d ε n = (M.tree d).loss.eval ε n := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun a d => (ordinarySemantics M).loss d ε n = (M.tree d).loss.eval ε n)
    (fun _ => rfl) (fun r children ih => ?_) d
  cases r with
  | transport e F =>
    change (∑ i : Fin 1, (e.eval S).reduction.loss.eval n
      ((ordinarySemantics M).loss (children i) ε n)) =
        (e.eval S).reduction.loss.eval n
          ((M.unary e F ▸ M.tree (children 0)).loss.eval ε n)
    rw [Fin.sum_univ_one, ih 0, loss_cast]
  | binary e F =>
    change (∑ i : Fin 2, (ordinaryBranch M (Crypto.Rule.binary e F) i).loss.eval n
      ((ordinarySemantics M).loss (children i) ε n)) =
        (S.binary e).leftLoss.eval n ((M.left e F ▸ M.tree (children 0)).loss.eval ε n) +
        (S.binary e).rightLoss.eval n ((M.right e F ▸ M.tree (children 1)).loss.eval ε n)
    erw [Fin.sum_univ_two, ih 0, ih 1, loss_cast, loss_cast]
    rfl

/-- Every terminal of the union belongs to the new part. -/
def realizeExtension {R : Rules K (machine P)} {N : Semantics R (interpreted M)}
    (E : N.Realized) : ((ordinarySemantics M).extend N).Realized := by
  intro r h
  cases r with
  | inl r => cases r <;> contradiction
  | inr r => exact E r h

end Crypto.Terminal
