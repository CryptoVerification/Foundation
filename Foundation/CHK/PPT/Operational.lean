module

public import Foundation.CHK.PPT.Family

/-!
# Running the encoded adversary

Operational interpretation of the two phases. Encoding the oracle is an operation of the
challenger. Any ill-typed call makes the time certificate fail. The two choices of secret
decryption policy below are the policies of the original game.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability

variable {Q R X : Type} {req : Q → Cell} {resp : R → Cell} {out : X → Cell}

theorem Implements.runs {p : Trace} {t : Query Q R X} {cap : Nat}
    (h : Implements req resp out p t cap) (o : Oracle) (f : Q → R)
    (ho : ∀ q, o (req q) = some (resp (f q))) :
    Runs o p cap ((t.run f).map out) := by
  induction h with
  | ret x n =>
    rw [Query.run, PMF.pure_map]
    exact Runs.ret _ _ _
  | step _ ih => exact ih.step
  | ask q _ ih =>
    refine ⟨⟨Nat.succ_pos _, _, ho q, (ih (f q)).time⟩, ?_⟩
    rw [Trace.law, ho, Option.getD_some]
    exact (ih (f q)).result
  | flip _ ih =>
    rw [Query.run, PMF.map_bind]
    exact ⟨⟨Nat.succ_pos _, fun b => (ih b).time⟩,
      congrArg (PMF.bind sampleBit) (funext fun b => (ih b).result)⟩
  | draw _ _ sample _ ih =>
    rw [Query.run, PMF.map_bind]
    exact (sample.localize o).bind ih
  | weaken _ le ih => exact ih.mono le

/-- The game's external oracle is defined only on encoded requests. -/
noncomputable def oracle (req : Q → Cell) (resp : R → Cell) (f : Q → R) : Oracle :=
  Function.extend req (fun q => some (resp (f q))) closed

theorem oracle_apply (inj : Function.Injective req) (resp : R → Cell) (f : Q → R) (q : Q) :
    oracle req resp f (req q) = some (resp (f q)) :=
  inj.extend_apply _ _ _

variable {S : SignatureScheme ProbComp} {I : IBE S.PublicKey S.Message}
    {E : Layout S I} {A : INDCCA2Adversary (scheme S I)} {P : Stages} {n t : Nat}

/-- The universally quantified extraction interface is inhabited for every answer function. -/
theorem answers_oracle (E : Layout S I) (a : S.PublicKey → Option I.PrivateKey) :
    Answers E (oracle E.vk (opt E.key) a) a :=
  oracle_apply E.vk.injective _ _

theorem Layout.cipher_injective (E : Layout S I) : Function.Injective E.cipher := by
  rintro ⟨vk, ct, sig⟩ ⟨vk', ct', sig'⟩ h
  simpa [Layout.cipher, Layout.signed, prod] using h

namespace Source

variable (src : Source E A P n t)
include src

theorem first (pk : I.PublicKey) (master : I.MasterKey) :
    Runs (oracle E.cipher E.answer (decrypt S I master)) (P.1.run n (E.pk pk)) t
      (((A.choose pk).run (decrypt S I master)).map (E.choice src.state)) :=
  (src.choose pk).runs _ _ (oracle_apply E.cipher_injective _ _)

theorem second (s : A.State) (ct : Ciphertext S) (master : I.MasterKey) :
    let f := INDCCA2.afterChallenge (scheme S I) master ct
    Runs (oracle E.cipher E.answer f) (P.2.run n (.pair (src.state s) (E.cipher ct))) t
      (((A.guess s ct).run f).map Cell.bit) :=
  (src.guess s ct).runs _ _ (oracle_apply E.cipher_injective _ _)

end Source

/-- Well-typed control paths, independent of any proposed Lean strategy. -/
def Legal (req : Q → Cell) (resp : R → Cell) (out : X → Cell)
    (p : Trace) (n : Nat) : Prop :=
  match p with
  | .ret c => ∃ x, c = out x
  | .step t => 0 < n ∧ Legal req resp out t (n - 1)
  | .flip k => 0 < n ∧ ∀ b, Legal req resp out (k b) (n - 1)
  | .ask q k => 0 < n ∧ (∃ a, q = req a) ∧ ∀ r, Legal req resp out (k (resp r)) (n - 1)

/-- Any time-bounded well-typed code unfolding can be reified, including adaptive calls. -/
theorem Legal.reify {p : Trace} {n : Nat} (h : Legal req resp out p n) :
    ∃ t, Implements req resp out p t n := by
  induction p generalizing n with
  | ret c =>
    obtain ⟨x, rfl⟩ := h
    exact ⟨_, .ret x n⟩
  | step t ih =>
    obtain ⟨hn, ht⟩ := h
    obtain ⟨q, hq⟩ := ih ht
    exact ⟨_, .weaken (.step hq) (by omega)⟩
  | flip k ih =>
    obtain ⟨hn, hk⟩ := h
    choose f hf using fun b => ih b (hk b)
    exact ⟨_, .weaken (.flip hf) (by omega)⟩
  | ask q k ih =>
    obtain ⟨hn, ⟨a, rfl⟩, hk⟩ := h
    choose f hf using fun r => ih (resp r) (hk r)
    exact ⟨_, .weaken (.ask a hf) (by omega)⟩

end CHK.PPT
