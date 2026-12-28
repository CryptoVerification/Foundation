module

public import Foundation.CHK.PPT.Operational
public import Foundation.CHK.PPT.Proof
public import Foundation.CHK.PPT.Time

/-!
# IND-CCA2 on finite adversary programs

The challenger uses the output cells of the first program to select a message. Only the
retained state cell and the encoded challenge are passed to the second program. For legal
programs the decoding fallback is unreachable. No typed adversary is an input to this game.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability
open scoped ENNReal

variable {S : SignatureScheme ProbComp} {I : IBE S.PublicKey S.Message}

/-- Play directly against two finite programs. -/
noncomputable def game (E : Layout S I) (P : Stages) (n : Nat) : PMF Bool :=
  I.setup.bind fun keys =>
    ((P.1.run n (E.pk keys.1)).law (oracle E.cipher E.answer (decrypt S I keys.2))).bind
      fun frame => sampleBit.bind fun bit =>
        Function.extend E.msg (fun m =>
          (encrypt S I keys.1 m).bind fun ct =>
            ((P.2.run n (.pair frame.snd.snd (E.cipher ct))).law
              (oracle E.cipher E.answer (INDCCA2.afterChallenge (scheme S I) keys.2 ct))).bind
                fun y => PMF.pure (y.test == bit))
          (fun _ => PMF.pure false) (if bit then frame.snd.fst else frame.fst)

variable {E : Layout S I} {A : INDCCA2Adversary (scheme S I)} {P : Stages} {n t : Nat}

/-- Running the encoded adversary gives exactly the full win distribution. -/
theorem Source.game_eq (src : Source E A P n t) :
    game E P n = INDCCA2.experiment (scheme S I) A := by
  unfold game INDCCA2.experiment
  apply congrArg (PMF.bind I.setup)
  funext keys
  rw [(src.first keys.1 keys.2).result, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext c
  apply congrArg (PMF.bind sampleBit)
  funext bit
  change Function.extend E.msg _ _ (if bit then E.msg c.2.1 else E.msg c.1) = _
  rw [← apply_ite E.msg, E.msg.injective.extend_apply]
  apply congrArg (PMF.bind _)
  funext ct
  change ((P.2.run n (.pair (src.state c.2.2) (E.cipher ct))).law _).bind _ = _
  rw [(src.second c.2.2 ct keys.2).result, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext y
  cases y <;> rfl

/-- Only states in the caller's invariant need to be valid inputs to the second entry point. -/
def WellFormed (E : Layout S I) (P : Stages) (n t : Nat) : Prop :=
  ∃ valid : Cell → Prop,
    (∀ pk, Legal E.cipher E.answer (E.choice (Subtype.val (p := valid)))
      (P.1.run n (E.pk pk)) t) ∧
    ∀ s, valid s → ∀ ct, Legal E.cipher E.answer Cell.bit
      (P.2.run n (.pair s (E.cipher ct))) t

/-- Replace a path budget by any sufficient static depth, keeping the interface checks. -/
theorem Legal.retime {Q R X : Type} {req : Q → Cell} {resp : R → Cell} {out : X → Cell}
    {p : Trace} {m u : Nat} (h : Legal req resp out p t)
    (d : p.Depth m) (le : m ≤ u) : Legal req resp out p u := by
  induction d generalizing t u with
  | ret => exact h
  | step _ ih => exact ⟨by omega, ih h.2 (by omega)⟩
  | flip _ ih => exact ⟨by omega, fun b => ih b (h.2 b) (by omega)⟩
  | ask _ _ ih => exact ⟨by omega, h.2.1, fun r => ih _ (h.2.2 r) (by omega)⟩
  | weaken _ lt ih => exact ih h (lt.trans le)

/-- A shared polynomial allowance inferred from the two finite instruction trees. -/
def clock (P : Stages) : Clock :=
  ⟨fun n => P.1.time n + P.2.time n, P.1.polynomial.add P.2.polynomial⟩

theorem WellFormed.retime (h : WellFormed E P n t) : WellFormed E P n ((clock P).time n) := by
  obtain ⟨valid, pre, post⟩ := h
  exact ⟨valid, fun pk => (pre pk).retime (P.1.depth n _) (Nat.le_add_right _ _),
    fun s hs ct => (post s hs ct).retime (P.2.depth n _) (Nat.le_add_left _ _)⟩

theorem WellFormed.reify (h : WellFormed E P n t) :
    ∃ A : INDCCA2Adversary (scheme S I), Nonempty (Source E A P n t) := by
  obtain ⟨valid, pre, post⟩ := h
  choose choose hchoose using fun pk => (pre pk).reify
  choose guess hguess using fun (s : Subtype valid) ct => (post s s.property ct).reify
  exact ⟨⟨Subtype valid, choose, guess⟩, ⟨⟨Subtype.val, hchoose, hguess⟩⟩⟩

namespace Suite

variable (D : Suite)

/-- A single pair of finite programs with a polynomial bound on every path. -/
def Admits (P : Stages) : Prop :=
  ∃ T : Clock, ∀ n, WellFormed (D.layout n) P n (T.time n)

/-- Pointwise well-formedness suffices. Uniform polynomial time follows from the syntax. -/
theorem admits_iff : D.Admits P ↔ ∀ n, ∃ t, WellFormed (D.layout n) P n t := by
  constructor
  · rintro ⟨T, h⟩ n
    exact ⟨T.time n, h n⟩
  · intro h
    exact ⟨clock P, fun n => (h n).choose_spec.retime⟩

theorem reify (h : D.Admits P) :
    ∃ A : D.Attack, D.cca.admissible (family D.S D.I) A ∧
      ∀ n, game (D.layout n) P n = INDCCA2.experiment (scheme (D.S n) (D.I n)) (A n) := by
  obtain ⟨T, ht⟩ := h
  choose A ha using fun n => (ht n).reify
  refine ⟨A, ⟨rfl, P, T, ha⟩, fun n => ?_⟩
  obtain ⟨src⟩ := ha n
  exact src.game_eq

/-- The PPT theorem directly for programs, via the same two-premise categorical proof. -/
theorem secure_code (hi : SecureOnWithin (selective D.S) D.ibe D.I)
    (hs : SecureOnWithin OneTime.strong D.ots D.S) (h : D.Admits P) :
    Negligible (fun n => guessingAdvantage (winProb (game (D.layout n) P n))) := by
  obtain ⟨A, ha, eq⟩ := D.reify h
  simp_rw [eq]
  exact D.secure hi hs A ha

theorem bounded_code {ε δ : Nat → ℝ≥0∞} (hi : BoundedByOnWithin (selective D.S) D.ibe D.I ε)
    (hs : BoundedByOnWithin OneTime.strong D.ots D.S δ) (h : D.Admits P) (n : Nat) :
    guessingAdvantage (winProb (game (D.layout n) P n)) ≤ ε n + δ n := by
  obtain ⟨A, ha, eq⟩ := D.reify h
  rw [eq]
  exact D.bounded hi hs A ha n

end Suite
end CHK.PPT
