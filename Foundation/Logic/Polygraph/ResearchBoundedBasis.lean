module

public import Foundation.Logic.Polygraph.StructuralCartesianOneHole

/-!
# Bounded coherence of typed composition with structural constant expansions

A terminating subsystem of the original cartesian wires and original steps.
Both sequential and tensor contexts are unrestricted. Only existing
CategoryCritical cells (at most three steps per generating boundary) are used.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.BoundedBasis
open CategoryCritical
variable {Atom : Type}
local infixr:70 " ⊙ " => Track.comp

inductive Base : {a b : Shape Atom} → Wire a b → Wire a b → Type where
  | assoc {a b c d} (p : Wire a b) (q : Wire b c) (r : Wire c d) :
      Base (.seq (.seq p q) r) (.seq p (.seq q r))
  | left {a b} (p : Wire a b) : Base (.seq (.identity a) p) p
  | right {a b} (p : Wire a b) : Base (.seq p (.identity b)) p
  | swap (a b : Shape Atom) : Base (.swap a b) (fork (snd a b) (fst a b))
  | associate (a b c : Shape Atom) : Base (.assoc a b c)
      (fork (.seq (fst (.pair a b) c) (fst a b)) (fork (.seq (fst (.pair a b) c) (snd a b))
          (snd (.pair a b) c)))
  | unassociate (a b c : Shape Atom) : Base (.unassoc a b c)
      (fork (fork (fst a (.pair b c)) (.seq (snd a (.pair b c)) (fst b c)))
        (.seq (snd a (.pair b c)) (snd b c)))
  | li (a : Shape Atom) : Base (.leftUnitInv a) (fork (.discard a) (.identity a))
  | ri (a : Shape Atom) : Base (.rightUnitInv a) (fork (.identity a) (.discard a))

def Base.root {a b : Shape Atom} {p q : Wire a b} : Base p q → Root p q
  | .assoc p q r => .assoc p q r
  | .left p => .leftId p
  | .right p => .rightId p
  | .swap a b => .swapExpand a b
  | .associate a b c => .assocExpand a b c
  | .unassociate a b c => .unassocExpand a b c
  | .li a => .leftUnitInvExpand a
  | .ri a => .rightUnitInvExpand a

inductive Move : {a b : Shape Atom} → Wire a b → Wire a b → Type where
  | hit {a b} {p q : Wire a b} : Base p q → Move p q
  | l {a b c} {p q : Wire a b} : Move p q → (f : Wire b c) → Move (.seq p f) (.seq q f)
  | r {a b c} (f : Wire a b) {p q : Wire b c} : Move p q → Move (.seq f p) (.seq f q)
  | tl {a b c d} {p q : Wire a b} : Move p q → (f : Wire c d) → Move (.tensor p f) (.tensor q f)
  | tr {a b c d} (f : Wire a b) {p q : Wire c d} : Move p q → Move (.tensor f p) (.tensor f q)

def Move.step : {a b : Shape Atom} → {p q : Wire a b} → Move p q → Step p q
  | _, _, _, _, .hit z => .root z.root
  | _, _, _, _, .l s f => .seqLeft s.step f
  | _, _, _, _, .r f s => .seqRight f s.step
  | _, _, _, _, .tl s f => .tensorLeft s.step f
  | _, _, _, _, .tr f s => .tensorRight f s.step

def weight : {a b : Shape Atom} → Wire a b → Nat
  | _, _, .seq p q => 2 * weight p + weight q + 1
  | _, _, .tensor p q => weight p + weight q + 1
  | _, _, .swap _ _ | _, _, .assoc _ _ _ | _, _, .unassoc _ _ _
  | _, _, .leftUnitInv _ | _, _, .rightUnitInv _ => 200
  | _, _, _ => 1

theorem Base.decreases {a b : Shape Atom} {p q : Wire a b} (s : Base p q) : weight q < weight p := by
  cases s <;> simp only [weight, fork, fst, snd] <;> omega

theorem Move.decreases {a b : Shape Atom} {p q : Wire a b} (s : Move p q) : weight q < weight p := by
  induction s with
  | hit z => exact z.decreases
  | _ => simp only [weight]; omega

abbrev Path {a b : Shape Atom} (p q : Wire a b) := RewritePath (fun u v => Move u v) p q

def run {a b : Shape Atom} : {p q : Wire a b} → Path p q → ProofTrack p q
  | _, _, .refl p => .refl p
  | _, _, .cons s w => .step s.step ⊙ run w

def put {a b c d : Shape Atom} (place : Placement a b c d) {p q : Wire a b} (s : Move p q) :
    Move (place.apply p) (place.apply q) :=
  match place with
  | .seqLeft f => .l s f
  | .seqRight f => .r f s
  | .tensorLeft f => .tl s f
  | .tensorRight f => .tr f s

theorem put_step {a b c d : Shape Atom} (place : Placement a b c d) {p q : Wire a b} (s : Move p q) :
    (put place s).step = place.step s.step := by cases place <;> rfl

def install {a b c d : Shape Atom} (place : Placement a b c d) {p q : Wire a b} (w : Path p q) :=
  w.map place.apply (fun s => put place s)

theorem run_install {a b c d : Shape Atom} (place : Placement a b c d) {p q : Wire a b} (w : Path p q) :
    run (install place w) = place.track (run w) := by
  induction w with
  | refl => rfl
  | cons s w ih => exact congrArg₂ Track.comp (congrArg Track.step (put_step place s)) ih

structure Join {a b : Shape Atom} {p q r : Wire a b} (s : Move p q) (t : Move p r) where
  target : Wire a b
  one : Path q target
  two : Path r target
  face : CategoryCritical.Cell (.step s.step ⊙ run one) (.step t.step ⊙ run two)

namespace Join
variable {a b c d : Shape Atom} {p q r u : Wire a b} {s : Move p q} {t : Move p r}

def flip (j : Join s t) : Join t s := ⟨_, j.two, j.one, j.face.symm⟩

def same (s : Move p q) : Join s s := ⟨_, .refl _, .refl _, .refl _⟩

def placed (j : Join s t) (place : Placement a b c d) : Join (put place s) (put place t) := by
  refine ⟨_, install place j.one, install place j.two, ?_⟩
  rw [run_install, run_install, put_step, put_step]
  exact whisker place j.face

def square (l : Move q u) (h : Move r u)
    (face : CategoryCritical.Cell (.step s.step ⊙ .step l.step) (.step t.step ⊙ .step h.step)) :
    Join s t :=
  ⟨_, .cons l (.refl _), .cons h (.refl _),
    (Four.comp (.refl _) (.rightUnit _)).trans (face.trans (Four.comp (.refl _) (.rightUnit _)).symm)⟩

def triangle (l : Move q r)
    (face : CategoryCritical.Cell (.step s.step ⊙ .step l.step) (.step t.step)) : Join s t :=
  ⟨_, .cons l (.refl _), .refl _,
    (Four.comp (.refl _) (.rightUnit _)).trans (face.trans (Four.rightUnit _).symm)⟩

end Join


def nested {a b c d e : Shape Atom} (p : Wire a b) (q : Wire b c) (r : Wire c d) (i : Wire d e) :
    Join (.hit (.assoc (.seq p q) r i)) (.l (.hit (.assoc p q r)) i) :=
  ⟨_, .cons (.hit (.assoc p q (.seq r i))) (.refl _),
    .cons (.hit (.assoc p (.seq q r) i)) (.cons (.r p (.hit (.assoc q r i))) (.refl _)),
    (Four.comp (.refl _) (.rightUnit _)).trans ((pentagonCell p q r i).trans
      (Four.comp (.refl _) (Four.comp (.refl _) (.rightUnit _))).symm)⟩

def heads {a b : Shape Atom} {p q r : Wire a b} (s : Base p q) (t : Base p r) :
    Join (.hit s) (.hit t) := by
  cases s <;> cases t <;> try exact Join.same _
  · exact Join.triangle (.r _ (.hit (.right _))) (rightUnitCell _ _)
  · exact ⟨_, .refl _, .refl _, Four.comp (unitCell _) (.refl _)⟩
  · exact (Join.triangle (.r _ (.hit (.right _))) (rightUnitCell _ _)).flip
  · exact ⟨_, .refl _, .refl _, Four.comp (unitCell _).symm (.refl _)⟩

def headJoin {a b : Shape Atom} {p q r : Wire a b} (s : Base p q) (t : Move p r) :
    Join (.hit s) t := by
  cases t with
  | hit t => exact heads s t
  | tl | tr => cases s
  | l t f =>
      cases s with
      | left => cases t with | hit t => cases t
      | right => exact Join.square t (.hit (.right _)) (rightNatural t.step)
      | assoc p q i =>
          cases t with
          | hit t =>
              cases t with
              | assoc => exact nested _ _ _ _
              | left => exact Join.triangle (.hit (.left _)) (leftUnitCell _ _)
              | right => exact Join.triangle (.r _ (.hit (.left _))) (middleUnitCell _ _)
          | l t g => exact Join.square (.l t _) (.hit (.assoc _ _ _)) (assocFirstNatural t.step _ _)
          | r g t =>
              exact Join.square (.r _ (.l t _)) (.hit (.assoc _ _ _)) (assocMiddleNatural _ t.step _)
  | r f t =>
      cases s with
      | left => exact Join.square t (.hit (.left _)) (leftNatural t.step)
      | right => cases t with | hit t => cases t
      | assoc p q i =>
          exact Join.square (.r _ (.r _ t)) (.hit (.assoc _ _ _)) (assocLastNatural _ _ t.step)

def separated {a b c : Shape Atom} {p p' : Wire a b} {q q' : Wire b c}
    (s : Move p p') (t : Move q q') : Join (.l s q) (.r p t) :=
  Join.square (.r p' t) (.l s q') (oldLift (.generator (.seqExchange s.step t.step)))

def separatedTensor {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    (s : Move p p') (t : Move q q') : Join (.tl s q) (.tr p t) :=
  Join.square (.tr p' t) (.tl s q') (oldLift (.generator (.tensorExchange s.step t.step)))

def resolve : {a b : Shape Atom} → {p q r : Wire a b} → (s : Move p q) → (t : Move p r) →
    Join s t
  | _, _, _, _, _, .hit s, t => headJoin s t
  | _, _, _, _, _, s, .hit t => (headJoin t s).flip
  | _, _, _, _, _, .l s f, .l t _ => (resolve s t).placed (.seqLeft f)
  | _, _, _, _, _, .l s _, .r _ t => separated s t
  | _, _, _, _, _, .r _ s, .l t _ => (separated t s).flip
  | _, _, _, _, _, .r f s, .r _ t => (resolve s t).placed (.seqRight f)
  | _, _, _, _, _, .tl s f, .tl t _ => (resolve s t).placed (.tensorLeft f)
  | _, _, _, _, _, .tl s _, .tr _ t => separatedTensor s t
  | _, _, _, _, _, .tr _ s, .tl t _ => (separatedTensor t s).flip
  | _, _, _, _, _, .tr f s, .tr _ t => (resolve s t).placed (.tensorRight f)
termination_by structural _ _ _ _ _ s _ => s

def Terminal {a b : Shape Atom} (p : Wire a b) : Prop := ∀ {q}, Move p q → False

def runComp {a b : Shape Atom} : {p q r : Wire a b} → (w : Path p q) → (z : Path q r) →
    CategoryCritical.Cell (run (w.comp z)) (run w ⊙ run z)
  | _, _, _, .refl _, _ => (Four.leftUnit _).symm
  | _, _, _, .cons s w, z =>
      (Four.comp (.refl (.step s.step)) (runComp w z)).trans (Four.assoc _ _ _).symm

def continueEdge {a b : Shape Atom} {p q r u : Wire a b} (s : Move p q) (w : Path q r)
    (z : Path r u) : CategoryCritical.Cell (.step s.step ⊙ run (w.comp z))
      ((.step s.step ⊙ run w) ⊙ run z) :=
  (Four.comp (.refl _) (runComp w z)).trans (Four.assoc _ _ _).symm

structure Residual {a b : Shape Atom} {p q n : Wire a b} (w : ProofTrack p q) (z : Path p n) where
  tail : Path q n
  square : CategoryCritical.Cell (w ⊙ run tail) (run z)

mutual

def pushOne {a b : Shape Atom} : {p q n : Wire a b} → (s : Move p q) → Terminal n →
    (z : Path p n) → Residual (.step s.step) z
  | _, _, _, s, hn, .refl _ => False.elim (hn s)
  | _, _, _, s, hn, .cons t y =>
      let j := resolve s t
      let rem := push j.two hn y
      ⟨j.one.comp rem.tail, (continueEdge s j.one rem.tail).trans
        ((Four.comp j.face (.refl _)).trans ((Four.assoc _ _ _).trans
          (Four.comp (.refl _) rem.square)))⟩
termination_by p _ _ _ _ _ => (weight p, 0)
decreasing_by exact Prod.Lex.left _ _ t.decreases

def push {a b : Shape Atom} : {p q n : Wire a b} → (w : Path p q) → Terminal n →
    (z : Path p n) → Residual (run w) z
  | _, _, _, .refl _, _, z => ⟨z, .leftUnit _⟩
  | _, _, _, .cons s w, hn, z =>
      let ih := pushOne s hn z
      let rest := push w hn ih.tail
      ⟨rest.tail, (Four.assoc _ _ _).trans
        ((Four.comp (.refl _) rest.square).trans ih.square)⟩
termination_by p _ _ _ _ _ => (weight p, 1)
decreasing_by
  · exact Prod.Lex.right _ (by decide)
  · exact Prod.Lex.left _ _ s.decreases

end


def compareTerminal {a b : Shape Atom} {n : Wire a b} (hn : Terminal n) :
    {p : Wire a b} → (w z : Path p n) → CategoryCritical.Cell (run w) (run z)
  | _, .refl _, .refl _ => .refl _
  | _, .refl _, .cons s _ => False.elim (hn s)
  | _, .cons s w, z =>
      let rem := pushOne s hn z
      (Four.comp (.refl (.step s.step)) (compareTerminal hn w rem.tail)).trans rem.square

abbrev Zigzag {a b : Shape Atom} (p q : Wire a b) := Track (fun u v => Move u v) p q

def forget {a b : Shape Atom} {p q : Wire a b} (w : Zigzag p q) : ProofTrack p q :=
  w.map id (fun s => s.step)


structure Span {a b : Shape Atom} (n : Wire a b) {p q : Wire a b} (w : ProofTrack p q) where
  forward : (z : Path p n) → Residual w z
  backward : (z : Path q n) → Σ t : Path p n, CategoryCritical.Cell (w ⊙ run z) (run t)

def Span.chain {a b : Shape Atom} {p q r n : Wire a b} {w : ProofTrack p q} {v : ProofTrack q r}
    (first : Span n w) (second : Span n v) : Span n (w ⊙ v) where
  forward z :=
    let one := first.forward z
    let two := second.forward one.tail
    ⟨two.tail, (Four.assoc _ _ _).trans ((Four.comp (.refl _) two.square).trans one.square)⟩
  backward z :=
    let two := second.backward z
    let one := first.backward two.1
    ⟨one.1, (Four.assoc _ _ _).trans ((Four.comp (.refl _) two.2).trans one.2)⟩

def reverseFace {a b : Shape Atom} {p q n : Wire a b} {w : ProofTrack p q}
    {z : Path p n} {t : Path q n} (h : CategoryCritical.Cell (w ⊙ run t) (run z)) :
    CategoryCritical.Cell (.inv w ⊙ run z) (run t) :=
  (Four.comp (.refl _) h.symm).trans ((Four.assoc _ _ _).symm.trans
    ((Four.comp (.leftInv w) (.refl _)).trans (Four.leftUnit _)))

def Span.reverse {a b : Shape Atom} {p q n : Wire a b} {w : ProofTrack p q} (f : Span n w) :
    Span n (.inv w) where
  forward z := ⟨(f.backward z).1, reverseFace (f.backward z).2⟩
  backward z := ⟨(f.forward z).tail, reverseFace (f.forward z).square⟩

def transport {a b : Shape Atom} {n : Wire a b} (hn : Terminal n) :
    {p q : Wire a b} → (w : Zigzag p q) → Span n (forget w)
  | _, _, .refl _ => ⟨fun z => ⟨z, .leftUnit _⟩, fun z => ⟨z, .leftUnit _⟩⟩
  | _, _, .step s => ⟨pushOne s hn, fun z => ⟨.cons s z, .refl _⟩⟩
  | _, _, .comp w v => (transport hn w).chain (transport hn v)
  | _, _, .inv w => (transport hn w).reverse


inductive Choice {a b : Shape Atom} (p : Wire a b) where
  | found {q} (s : Move p q)
  | done (endAt : Terminal p)

def sequenceChoice {a b c : Shape Atom} (f : Wire a b) (g : Wire b c)
    (left : Choice f) (right : Choice g) : Choice (.seq f g) := by
  cases left with
  | found s => exact .found (.l s g)
  | done h =>
    cases right with
    | found s => exact .found (.r f s)
    | done k =>
      have atTop : (Σ t, Base (.seq f g) t) ⊕ PLift (∀ {t}, Base (.seq f g) t → False) := by
        cases f with
        | seq p q => exact .inl ⟨_, .assoc p q g⟩
        | identity => exact .inl ⟨_, .left _⟩
        | _ =>
          cases g with
          | identity => exact .inl ⟨_, .right _⟩
          | _ => exact .inr ⟨by intro t z; cases z⟩
      cases atTop with
      | inl v => exact .found (.hit v.2)
      | inr v =>
        apply Choice.done
        intro t z
        cases z with
        | hit b => exact v.down b
        | l s _ => exact h s
        | r _ s => exact k s

def tensorChoice {a b c d : Shape Atom} (f : Wire a b) (g : Wire c d)
    (left : Choice f) (right : Choice g) : Choice (.tensor f g) := by
  cases left with
  | found s => exact .found (.tl s g)
  | done h =>
    cases right with
    | found s => exact .found (.tr f s)
    | done k =>
      apply Choice.done
      intro t z
      cases z with
      | hit b => cases b
      | tl s _ => exact h s
      | tr _ s => exact k s

def choose : {a b : Shape Atom} → (p : Wire a b) → Choice p
  | _, _, .seq f g => sequenceChoice f g (choose f) (choose g)
  | _, _, .tensor f g => tensorChoice f g (choose f) (choose g)
  | _, _, .swap a b => .found (.hit (.swap a b))
  | _, _, .assoc a b c => .found (.hit (.associate a b c))
  | _, _, .unassoc a b c => .found (.hit (.unassociate a b c))
  | _, _, .leftUnitInv a => .found (.hit (.li a))
  | _, _, .rightUnitInv a => .found (.hit (.ri a))
  | _, _, .identity _ => .done (by intro t z; cases z with | hit b => cases b)
  | _, _, .copy _ => .done (by intro t z; cases z with | hit b => cases b)
  | _, _, .discard _ => .done (by intro t z; cases z with | hit b => cases b)
  | _, _, .leftUnit _ => .done (by intro t z; cases z with | hit b => cases b)
  | _, _, .rightUnit _ => .done (by intro t z; cases z with | hit b => cases b)

structure Reduction {a b : Shape Atom} (p : Wire a b) where
  target : Wire a b
  path : Path p target
  terminal : Terminal target

def reduce {a b : Shape Atom} (p : Wire a b) : Reduction p :=
  match choose p with
  | .done h => ⟨_, .refl p, h⟩
  | .found (q := q) s =>
    have _h := s.decreases
    let ih := reduce q
    ⟨ih.target, .cons s ih.path, ih.terminal⟩
termination_by weight p
decreasing_by assumption

def cancel {a b : Shape Atom} {p q n : Wire a b} {s t : ProofTrack p q} (z : ProofTrack q n)
    (h : CategoryCritical.Cell (s ⊙ z) (t ⊙ z)) : CategoryCritical.Cell s t :=
  let undo (v : ProofTrack p q) : CategoryCritical.Cell ((v ⊙ z) ⊙ .inv z) v :=
    (Four.assoc _ _ _).trans ((Four.comp (.refl _) (.rightInv z)).trans (Four.rightUnit _))
  (undo s).symm.trans ((Four.comp h (.refl _)).trans (undo t))

/-- Both paths can contain arbitrary inverses, branches and changes of direction. -/
def compare {a b : Shape Atom} {p q : Wire a b} (s t : Zigzag p q) :
    CategoryCritical.Cell (forget s) (forget t) :=
  let n := reduce p
  let one := (transport n.terminal s).forward n.path
  let two := (transport n.terminal t).forward n.path
  cancel (run one.tail) (one.square.trans
    (two.square.symm.trans (Four.comp (.refl _) (compareTerminal n.terminal two.tail one.tail))))


/-- Largest number of rewrite leaves in any generating boundary actually
used by a comparison. Whiskering does not erase its inner occurrence. -/
def peakWidth {a b : Shape Atom} : {p q : Wire a b} → {s t : ProofTrack p q} →
    CategoryCritical.Cell s t → Nat
  | _, _, s, t, .generator _ => max (stepCount s) (stepCount t)
  | _, _, _, _, .symm h | _, _, _, _, .inverse h => peakWidth h
  | _, _, _, _, .trans h k | _, _, _, _, .comp h k => max (peakWidth h) (peakWidth k)
  | _, _, _, _, _ => 0

theorem width_bound {a b : Shape Atom} {p q : Wire a b} {s t : ProofTrack p q}
    (h : CategoryCritical.Cell s t) : peakWidth h ≤ 3 := by
  induction h with
  | generator g => exact max_le g.boundaries_bounded.1 g.boundaries_bounded.2
  | symm _ ih | inverse _ ih => exact ih
  | comp _ _ ih jh | trans _ _ ih jh => exact max_le ih jh
  | _ => exact Nat.zero_le _

theorem bounded_complete {a b : Shape Atom} {p q : Wire a b} (s t : Zigzag p q) :
    ∃ h : CategoryCritical.Cell (forget s) (forget t), peakWidth h ≤ 3 :=
  ⟨compare s t, width_bound _⟩

theorem pentagon_width {a b c d e : Shape Atom} (p : Wire a b) (q : Wire b c)
    (r : Wire c d) (u : Wire d e) : peakWidth (nested p q r u).face = 3 := by rfl

theorem exchange_width {a b c d : Shape Atom} {p p' : Wire a b} {q q' : Wire c d}
    (s : Move p p') (t : Move q q') : peakWidth (separatedTensor s t).face = 2 := by rfl


/-- Membership can be checked on the old syntax, without rebuilding endpoints. -/
def included (i : Fin 18) : Bool :=
  i.val < 3 || (10 ≤ i.val && i.val ≤ 12) || i.val == 15 || i.val == 16

def checkStep : {a b : Shape Atom} → {p q : Wire a b} → Step p q → Bool
  | _, _, _, _, .root r => included r.code
  | _, _, _, _, .seqLeft s _ | _, _, _, _, .seqRight _ s
  | _, _, _, _, .tensorLeft s _ | _, _, _, _, .tensorRight _ s => checkStep s

def check {a b : Shape Atom} : {p q : Wire a b} → ProofTrack p q → Bool
  | _, _, .step s => checkStep s
  | _, _, .refl _ => true
  | _, _, .inv w => check w
  | _, _, .comp w v => check w && check v

def rootOf {a b : Shape Atom} {p q : Wire a b} (r : Root p q) (h : included r.code = true) :
    {s : Move p q // s.step = .root r} := by
  cases r with
  | assoc => exact ⟨.hit (.assoc _ _ _), rfl⟩
  | leftId => exact ⟨.hit (.left _), rfl⟩
  | rightId => exact ⟨.hit (.right _), rfl⟩
  | swapExpand => exact ⟨.hit (.swap _ _), rfl⟩
  | assocExpand => exact ⟨.hit (.associate _ _ _), rfl⟩
  | unassocExpand => exact ⟨.hit (.unassociate _ _ _), rfl⟩
  | leftUnitInvExpand => exact ⟨.hit (.li _), rfl⟩
  | rightUnitInvExpand => exact ⟨.hit (.ri _), rfl⟩
  | _ => exact False.elim (Bool.false_ne_true h)

def moveOf : {a b : Shape Atom} → {p q : Wire a b} → (s : Step p q) →
    checkStep s = true → {m : Move p q // m.step = s}
  | _, _, _, _, .root r, h => rootOf r h
  | _, _, _, _, .seqLeft s f, h =>
      ⟨.l (moveOf s h).1 f, congrArg (fun t => Step.seqLeft t f) (moveOf s h).2⟩
  | _, _, _, _, .seqRight f s, h =>
      ⟨.r f (moveOf s h).1, congrArg (Step.seqRight f) (moveOf s h).2⟩
  | _, _, _, _, .tensorLeft s f, h =>
      ⟨.tl (moveOf s h).1 f, congrArg (fun t => Step.tensorLeft t f) (moveOf s h).2⟩
  | _, _, _, _, .tensorRight f s, h =>
      ⟨.tr f (moveOf s h).1, congrArg (Step.tensorRight f) (moveOf s h).2⟩

def recover {a b : Shape Atom} : {p q : Wire a b} → (w : ProofTrack p q) →
    check w = true → {z : Zigzag p q // forget z = w}
  | _, _, .step s, h => ⟨.step (moveOf s h).1, congrArg Track.step (moveOf s h).2⟩
  | _, _, .refl _, _ => ⟨.refl _, rfl⟩
  | _, _, .inv w, h => ⟨.inv (recover w h).1, congrArg Track.inv (recover w h).2⟩
  | _, _, .comp w v, h =>
      let left := recover w (Bool.and_eq_true _ _ |>.mp h).1
      let right := recover v (Bool.and_eq_true _ _ |>.mp h).2
      ⟨.comp left.1 right.1, congrArg₂ Track.comp left.2 right.2⟩

def checkedCompare {a b : Shape Atom} {p q : Wire a b} (s t : ProofTrack p q)
    (hs : check s = true) (ht : check t = true) : CategoryCritical.Cell s t :=
  (recover s hs).2 ▸ (recover t ht).2 ▸ compare (recover s hs).1 (recover t ht).1

theorem checked_bound {a b : Shape Atom} {p q : Wire a b} (s t : ProofTrack p q)
    (hs : check s = true) (ht : check t = true) : peakWidth (checkedCompare s t hs ht) ≤ 3 :=
  width_bound _

end Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.BoundedBasis
