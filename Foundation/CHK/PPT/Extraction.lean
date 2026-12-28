module

public import Foundation.CHK.PPT.Service

/-!
# Compiling to selective-ID encryption

The three emitted programs commit, choose messages, and guess. The execution theorem
holds for every encoded extraction function, with a separate bound for each stage.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability Wire

/-- Budget for replaying one stage, including the handler input frame. -/
def stage (t u : Nat) := t * (fee u + 41) + 50

/-- Uniform cap for any single emitted entry point. -/
def budget (t u : Nat) := 2 * stage t u + 4 * u + 200

/-- Commitment, message selection and guessing programs, in protocol order. -/
abbrev ExtractionCode := Code × Code × Code

/-- Run one stage with extraction forwarding and unpack its ordinary return value. -/
def forwardStage (L : Library) (arg target : Wire) (body : Code) : Code :=
  .snd (protect arg body (.feed (.pair target root.r) (forward L)))

/-- Emit the three selective-ID entry points. -/
def compileIBE (L : Library) (P : Stages) : ExtractionCode :=
  (.keep L.keygen (pair root.r.l root.r).code,
   .keep (forwardStage L root.r root.l.l.l P.1)
     (pair root.r.l (pair root.r.r.l (pair root.l.l root.r.r.r))).code,
   .keep (.feed (pair root.l.l.r root.r) L.sign)
     (forwardStage L (pair root.l.l.r (pair root.l.l.l.l (pair root.l.r root.r)))
       root.l.l.l.l.l P.2))

variable {S : SignatureScheme ProbComp} {I : IBE S.PublicKey S.Message}
    {L : Library} {E : Layout S I} {n u t : Nat}

/-- The external oracle agrees with the typed extraction map on all identities. -/
def Answers (E : Layout S I) (o : Oracle) (answer : S.PublicKey → Option I.PrivateKey) :=
  ∀ id, o (E.vk id) = some (opt E.key (answer id))

/-- A uniform selective-ID implementation must realize all three phases. -/
structure Extraction (E : Layout S I) (B : I.Adversary) (P : ExtractionCode)
    (n cap : Nat) where
  /-- Private data retained after the identity commitment. -/
  init : B.Init → Cell
  /-- Private data passed to the guessing program. -/
  state : B.State → Cell
  /-- Produce the target identity before seeing the public key. -/
  commit : Runs closed (P.1.run n .nil) cap (B.commit.map (prod E.vk init))
  /-- Choose two messages under any consistent extraction oracle. -/
  choose : ∀ i pk o a, Answers E o a →
    Runs o (P.2.1.run n (.pair (init i) (E.pk pk))) cap
      (((B.choose i pk).run a).map (E.choice state))
  /-- Return the final bit under any consistent extraction oracle. -/
  guess : ∀ s ct o a, Answers E o a →
    Runs o (P.2.2.run n (.pair (state s) (E.ct ct))) cap
      (((B.guess s ct).run a).map Cell.bit)

private theorem clear {Q R X : Type} (p : Query Q R X) (f : Q → R) :
    p.monitor f (fun _ => (none : Option Unit)) = (p.run f).map Sum.inr := by
  induction p with
  | done => simp [Query.monitor, Query.run, PMF.pure_map]
  | ask _ _ ih => simp [Query.monitor, Query.run, ih]
  | draw _ _ ih => simp [Query.monitor, Query.run, PMF.map_bind, ih]

variable (cert : ImplementsLibrary L E n u)
include cert

theorem stage_runs {X : Type} {out : X → Cell} {q : (scheme S I).Decryption X}
    {arg target : Wire} {x : Cell} {body : Code}
    (h : Implements E.cipher E.answer out (body.run n (arg.read x)) q t)
    (o : Oracle) (a : S.PublicKey → Option I.PrivateKey) (ha : Answers E o a)
    (vk : S.PublicKey) (hv : ∀ y, target.read (.pair x y) = E.vk vk)
    (hc : arg.cost ≤ 40) (ht : target.cost ≤ 30) :
    Runs o ((forwardStage L arg target body).run n x) (stage t u)
      (((q.handle (handle S I vk)).run a).map out) := by
  have hh : ∀ c, ((handle S I vk c).run a) =
      PMF.pure (response (S := S) I a vk c) := by
    intro c
    unfold handle response
    split_ifs <;> rfl
  rw [Query.run_handle q _ _ _ hh]
  have cover := protect_runs (service := .feed (.pair target root.r) (forward L))
    (fee := fee u + 40) (cap := t * (fee u + 41) + 45) arg h o
    (response (S := S) I a vk) (fun _ => (none : Option Unit)) (fun _ => .nil)
    (by
      intro c
      refine Runs.feed (a := fee u) ?_ ?_
      · change Runs _ ((forward L).run n (.pair (target.read (.pair x (E.cipher c)))
          (E.cipher c))) _ _
        rw [hv]
        exact forward_runs cert o a ha vk c
      · simp [cost]; omega) (by
      change arg.cost + t * (fee u + 41) + 2 ≤ t * (fee u + 41) + 45
      omega)
  rw [clear, PMF.map_comp] at cover
  unfold forwardStage stage
  rw [Code.run]
  refine Runs.mono (Runs.step (Runs.bind (m := 0) (f := fun b => PMF.pure (out b))
    cover ?_)) (by omega)
  exact fun _ => Runs.ret _ _ 0

/-- Compile every timed two-phase adversary to the actual selective-ID reduction. -/
def extraction {A : INDCCA2Adversary (scheme S I)} {P : Stages}
    (src : Source E A P n t) :
    Extraction E (toIBE S I A) (compileIBE L P) n (budget t u) where
  init := E.keys
  state := prod E.keys src.state
  commit := by
    simp only [compileIBE, toIBE, PMF.map_bind, PMF.pure_map]
    refine Runs.keep (b := 10) cert.keygen ?_ (by unfold budget; omega)
    intro keys
    exact (Wire.runs (pair root.r.l root.r) _ _ _).mono (by decide)
  choose := by
    intro keys pk o a ha
    simp only [compileIBE, toIBE, Query.run_bind, Query.run_pure, PMF.map_bind, PMF.pure_map]
    refine Runs.keep (a := stage t u) (b := 40) (e := E.choice src.state)
      ?_ ?_ (by unfold budget; omega)
    · exact stage_runs cert (src.choose pk) o a ha keys.1 (fun _ => rfl) (by decide) (by decide)
    · intro choice
      exact (Wire.runs (pair root.r.l (pair root.r.r.l (pair root.l.l root.r.r.r)))
        _ _ _).mono (by decide)
  guess := by
    intro state ct o a ha
    simp only [compileIBE, toIBE, Query.run, PMF.map_bind]
    refine Runs.keep (a := u + 10) (b := stage t u) (e := E.sig)
      ?_ ?_ (by unfold budget; omega)
    · exact Runs.feed (a := u) ((cert.sign state.1.2 ct).localize o)
        (by simp [cost]; omega)
    · intro sig
      exact stage_runs cert (src.guess state.2 (state.1.1, ct, sig)) o a ha state.1.1
        (fun _ => rfl) (by decide) (by decide)

end CHK.PPT
