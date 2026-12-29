module

public import Foundation.CHK.PPT.Extraction

/-!
# Compiling to one-time signatures

The first program either submits an early witness or returns a message and a suspended
frame. The second program accepts just that frame and the challenger's signature. Both run
without any external calls. Thus signing happens at most once, outside the local machine.
-/

@[expose] public section

namespace CHK.PPT

open Foundation.Probability Wire

variable {S : SignatureScheme ProbComp} {I : IBE S.PublicKey S.Message}

/-- Either a direct submission or a signing request with saved state. -/
abbrev Offer (S : SignatureScheme ProbComp) (X : Type) :=
  OneTime.Pair S ⊕ (S.Message × X)

/-- Turn a first-stage result and a resumption function into a one-time attempt. -/
noncomputable def submit {X : Type} (resume : X → S.Signature → PMF (Option (OneTime.Pair S))) :
    Offer S X → OneTime.Attempt S
  | .inl w => .submit w
  | .inr (c, x) => .sign c (resume x)

/-- A machine realization of an arbitrary strong one-time strategy. -/
structure Signing (E : Layout S I) (B : OneTime.Adversary S)
    (P : Stages) (n cap : Nat) where
  /-- Private state saved across the signing request. -/
  State : Type
  /-- Encode the suspended computation. -/
  encode : State → Cell
  /-- First-stage distribution for each verification key. -/
  offer : S.PublicKey → PMF (Offer S State)
  /-- Final submission after receiving the signature. -/
  resume : State → S.Signature → PMF (Option (OneTime.Pair S))
  /-- Recover the typed adversary by joining both stages. -/
  realizes : ∀ vk, (offer vk).map (submit resume) = B.play vk
  /-- Implement the first stage without any external oracle. -/
  start : ∀ vk, Runs closed (P.1.run n (E.vk vk)) cap
    ((offer vk).map (tag E.signed (prod E.ct encode)))
  /-- Implement resumption on every saved state and signature. -/
  finish : ∀ state sig, Runs closed (P.2.run n (.pair (encode state) (E.sig sig))) cap
    ((resume state sig).map (opt E.signed))

namespace Strategy

variable (S : SignatureScheme ProbComp) (I : IBE S.PublicKey S.Message)
    (A : INDCCA2Adversary (scheme S I))

/-- Target key, master secret, adversary state and ciphertext awaiting a signature. -/
abbrev Frame := S.PublicKey × I.MasterKey × A.State × S.Message

/-- Run the monitored second stage after signing. -/
noncomputable def resume (x : Frame S I A) :=
  secondPhase S I A x.1 x.2.1 x.2.2.1 x.2.2.2

/-- Keep an early submission or prepare the challenge for signing. -/
noncomputable def issue (vk : S.PublicKey) (setup : I.PublicKey × I.MasterKey) :
    First S I A → PMF (Offer S (Frame S I A))
  | .inl w => PMF.pure (.inl w)
  | .inr c => sampleBit.bind fun bit =>
    (I.encrypt setup.1 vk (if bit then c.2.1 else c.1)).bind fun ct =>
      PMF.pure (.inr (ct, vk, setup.2, c.2.2, ct))

/-- Simulate setup and monitor requests before the challenge. -/
noncomputable def offer (vk : S.PublicKey) : PMF (Offer S (Frame S I A)) :=
  I.setup.bind fun setup =>
    ((A.choose setup.1).monitor (simulated S I setup.2 vk) (flag S vk none)).bind
      (issue S I A vk setup)

theorem realizes (vk : S.PublicKey) :
    (offer S I A vk).map (submit (S := S) (resume S I A)) = (toOneTime S I A).play vk := by
  unfold offer toOneTime
  simp only [PMF.map_bind]
  apply congrArg (PMF.bind I.setup)
  funext setup
  apply congrArg (PMF.bind _)
  funext z
  cases z <;> simp [issue, attempt, PMF.map_bind, PMF.pure_map, submit, resume]

end Strategy

/-- Assemble the input to the local inspection routine. -/
def localHandler (L : Library) (target master prior : Wire) :=
  Code.feed (pair (pair target (pair master prior)) root.r) (inspect L)

/-- Run message selection without a previous signature. -/
def chooseCode (L : Library) (P : Stages) :=
  protect root.r.l P.1 (localHandler L root.l.l root.l.r.r zero)

/-- Monitor the second stage with the signed challenge marked as used. -/
def guessCode (L : Library) (P : Stages) :=
  protect (pair root.l.r.r.l (pair root.l.l (pair root.l.r.r.r root.r))) P.2
    (localHandler L root.l.l.l root.l.l.r.l (stop (pair root.l.l.r.r.r root.l.r)))

/-- Encrypt the selected message using the saved parameters and target key. -/
def encryptCode (L : Library) (m : Wire) :=
  Code.feed (pair root.l.l.r.l (pair root.l.l.l m)) L.encrypt

/-- Pack a signing request together with the suspended registers. -/
def returnFrame :=
  (reply (pair root.r (pair root.l.l.l.l
    (pair root.l.l.l.r.r (pair root.l.l.r.r.r.r root.r))))).code

/-- Propagate an early submission or flip a fresh bit and prepare a signing request. -/
def issueCode (L : Library) :=
  Code.branch root.r.l.code
    (.keep .coin (.keep (.branch root.r.code
      (encryptCode L root.l.r.r.r.l) (encryptCode L root.l.r.r.l)) returnFrame))
    root.r.code

/-- The compiled strong one-time adversary. -/
def compileSignature (L : Library) (P : Stages) : Stages :=
  (.keep (.feed zero L.setup) (.keep (chooseCode L P) (issueCode L)),
   .seq (guessCode L P) (.branch root.l.code .nil .input))

variable {L : Library} {E : Layout S I} {n u t : Nat}
    {A : INDCCA2Adversary (scheme S I)} {P : Stages}

/-- Encode the private state retained across the single signing request. -/
def frame (E : Layout S I) (src : Source E A P n t) :=
  prod E.vk (prod E.master (prod src.state E.ct))

variable (cert : ImplementsLibrary L E n u) (src : Source E A P n t)
include cert src

theorem choose_runs (vk : S.PublicKey) (setup : I.PublicKey × I.MasterKey) :
    Runs closed ((chooseCode L P).run n (.pair (E.vk vk) (E.setup setup))) (stage t u)
      ((((A.choose setup.1).monitor (simulated S I setup.2 vk) (flag S vk none))).map
        (tag E.signed (E.choice src.state))) := by
  unfold chooseCode stage
  refine protect_runs (fee := fee u + 40) _ (src.choose setup.1) _ _ _ _ ?_ ?_
  · intro q
    unfold localHandler
    exact Runs.feed (a := fee u) (inspect_runs cert setup.2 vk none q)
      (by simp [cost]; omega)
  · change 3 + t * (fee u + 41) + 2 ≤ t * (fee u + 41) + 50
    omega

theorem guess_runs (x : Strategy.Frame S I A) (sig : S.Signature) :
    Runs closed ((guessCode L P).run n (.pair (frame E src x) (E.sig sig))) (stage t u)
      (((A.guess x.2.2.1 (x.1, x.2.2.2, sig)).monitor (simulated S I x.2.1 x.1)
        (flag S x.1 (some (x.2.2.2, sig)))).map (tag E.signed Cell.bit)) := by
  unfold guessCode stage
  refine protect_runs (fee := fee u + 40) _ (src.guess x.2.2.1 (x.1, x.2.2.2, sig)) _ _ _ _ ?_ ?_
  · intro q
    unfold localHandler
    exact Runs.feed (a := fee u) (inspect_runs cert x.2.1 x.1 (some (x.2.2.2, sig)) q)
      (by simp [cost, stop]; omega)
  · rw [Nat.add_assoc (fee u) 40 1, show (40 : Nat) + 1 = 41 from rfl]
    simp [cost]; omega

omit cert src in
theorem coin_runs (n : Nat) (x : Cell) :
    Runs closed (Code.coin.run n x) 1 (sampleBit.map Cell.bit) :=
  ⟨⟨Nat.zero_lt_one, fun _ => trivial⟩, rfl⟩

theorem issue_runs (vk : S.PublicKey) (setup : I.PublicKey × I.MasterKey)
    (z : First S I A) :
    Runs closed ((issueCode L).run n
      (.pair (.pair (E.vk vk) (E.setup setup)) (tag E.signed (E.choice src.state) z)))
      (u + 120)
      ((Strategy.issue S I A vk setup z).map (tag E.signed (prod E.ct (frame E src)))) := by
  unfold issueCode
  refine Runs.branch (b := u + 110) (root.r.l.runs _ _ _) ?_ (by simp [cost]; omega)
  cases z with
  | inl w =>
    rw [Strategy.issue, PMF.pure_map]
    exact (root.r.runs _ _ _).mono (by simp [cost])
  | inr c =>
    simp only [Strategy.issue, PMF.map_bind, PMF.pure_map]
    change Runs _ (Code.run n _ (.keep .coin _)) _ _
    refine Runs.keep (b := u + 100) (coin_runs _ _) ?_ (by omega)
    intro bit
    refine Runs.keep (a := u + 45) (b := 50) (e := E.ct) ?_ ?_ (by omega)
    · refine Runs.branch (b := u + 40) (root.r.runs _ _ _) ?_ (by simp [cost]; omega)
      cases bit
      · exact Runs.feed (w := pair root.l.l.r.l (pair root.l.l.l root.l.r.r.l))
          (a := u) (cert.encrypt setup.1 vk c.1) (by simp [cost]; omega)
      · exact Runs.feed (w := pair root.l.l.r.l (pair root.l.l.l root.l.r.r.r.l))
          (a := u) (cert.encrypt setup.1 vk c.2.1) (by simp [cost]; omega)
    · intro ct
      unfold returnFrame
      exact Runs.wire (by decide)

/-- The actual one-time reduction, including all work before and after the signing request. -/
noncomputable def signing : Signing E (toOneTime S I A) (compileSignature L P) n (budget t u) where
  State := Strategy.Frame S I A
  encode := frame E src
  offer := Strategy.offer S I A
  resume := Strategy.resume S I A
  realizes := Strategy.realizes S I A
  start := by
    intro vk
    simp only [compileSignature, Strategy.offer, PMF.map_bind]
    refine Runs.keep (a := u + 2) (b := stage t u + u + 130) (e := E.setup)
      ?_ ?_ (by unfold budget; omega)
    · exact Runs.feed (a := u) cert.setup (by simp [cost]; omega)
    · intro setup
      exact Runs.keep (b := u + 120) (choose_runs cert src vk setup)
        (issue_runs cert src vk setup) (by omega)
  finish := by
    intro x sig
    simp only [compileSignature, Strategy.resume, secondPhase, PMF.map_bind, PMF.pure_map]
    rw [Code.run]
    refine Runs.mono (Runs.step (Runs.bind (m := 6) (guess_runs cert src x sig) ?_))
      (by unfold budget; omega)
    intro result
    refine Runs.branch (b := 1) (root.l.runs _ _ _) ?_ (by decide)
    cases result <;> exact (Runs.ret _ _ 0).step

end CHK.PPT
