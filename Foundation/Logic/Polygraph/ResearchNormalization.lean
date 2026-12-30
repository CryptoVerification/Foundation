module

public import Foundation.Logic.Polygraph.StructuralCartesianProjectedSubstitutionCoherence

/-!
# Horizontal composition of reified routing layouts

A derived comparison between normalizing both tensors separately and
contracting the two projected branches first. All four components are
reified layouts. No generator for a normalization path is assumed.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher
namespace ExpansionCritical.Horizontal
open TypedRouting AssociatorPaths LiftSelection LoopCoherence
variable {Atom : Type}
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
local infixr:70 " ⊙ " => Track.comp

/-- Moving a projection through substitution changes the endpoint by transport. -/
def correction (s : Side) (e : Shape Atom) {a b : Shape Atom} (f : Layout a b) :
    {c : Shape Atom} → (g : Layout b c) →
    ProofTrack (reify (mapLayout s e (a := a) (substitute f g)))
      (reify (substitute (mapLayout s e (a := a) f) g))
  | .atom _, slot => by
      cases s
      · exact LiftSelection.correction .left e (a := a) f slot
      · exact LiftSelection.correction .right e (a := a) f slot
  | .unit, _ => .refl _
  | .pair _ _, g => ProjectedTrackNaturality.forkPaths
      (correction s e f g.1) (correction s e f g.2)

theorem correction_count (s : Side) (e : Shape Atom) {a b c : Shape Atom}
    (f : Layout a b) (g : Layout b c) : stepCount (correction s e f g) = 0 := by
  induction c with
  | atom =>
      cases s
      · exact LiftSelection.correction_count .left e (a := a) f g
      · exact LiftSelection.correction_count .right e (a := a) f g
  | unit => rfl
  | pair c d one two => exact SubstitutionUnit.fork_count_eq_zero (one g.1) (two g.2)

def liftFirst (s : Side) (e : Shape Atom) {a b c : Shape Atom} (f : Layout a b)
    (g : Layout b c) :=
  seqLeftTrack (reify g) (lift s e (a := a) f).toTrack ⊙
    (seqNormal (mapLayout s e (a := a) f) g).toTrack

def contractFirst (s : Side) (e : Shape Atom) {a b c : Shape Atom}
    (f : Layout a b) (g : Layout b c) :=
  alpha (projection s a e) (reify f) (reify g) ⊙
    (seqRightTrack (projection s a e) (seqNormal f g).toTrack ⊙
      ((lift s e (a := a) (substitute f g)).toTrack ⊙ correction s e f g))

/-- LiftSelection for a whole output layout, including duplicated and erased inputs. -/
def liftCompare (s : Side) (e : Shape Atom) {a b : Shape Atom} (f : Layout a b) :
    {c : Shape Atom} → (g : Layout b c) →
    Cell (liftFirst s e f g) (contractFirst s e f g)
  | .atom _, slot => by
      cases s <;> refine Four.trans (LiftSelection.compare _ e (a := a) f slot) ?_ <;>
        four_assoc_ctx
  | .unit, _ => oldLift (ObservationCoherence.terminalParallel _ _)
  | .pair c d, g => by
      let p := projection s a e
      let u := reify f
      let v := fork (reify g.1) (reify g.2)
      let l := (seqNormal f g.1).toTrack
      let r := (seqNormal f g.2).toTrack
      let nl := (lift s e (a := a) (substitute f g.1)).toTrack
      let nr := (lift s e (a := a) (substitute f g.2)).toTrack
      let cl := correction s e f g.1
      let cr := correction s e f g.2
      let tl := (seqNormal (mapLayout s e (a := a) f) g.1).toTrack
      let tr := (seqNormal (mapLayout s e (a := a) f) g.2).toTrack
      have square := DistributionSubstitutionPasting.pair p u (reify g.1) (reify g.2)
        (lift s e (a := a) f).toTrack l r (nl ⊙ cl) (nr ⊙ cr) tl tr
        ((Four.comp (.refl (.inv (alpha p u (reify g.1)))) (liftCompare s e f g.1)).trans
          (FourNaturality.undoInversePrefix _ _)).symm
        ((Four.comp (.refl (.inv (alpha p u (reify g.2)))) (liftCompare s e f g.2)).trans
          (FourNaturality.undoInversePrefix _ _)).symm
      refine Four.trans ?_ (Four.trans
        ((Four.comp (.refl (alpha p u v)) square).trans (FourNaturality.undoLeft _ _)).symm ?_)
      · four_assoc_ctx
      · cases s <;> four_rewrite_ctx (forkComp nl cl nr cr)


/-- Commute lifting both branches past a single projection and substitution. -/
def slide {x a b c : Shape Atom} {p p' : Wire x a} {u u' : Wire x b}
    {w : Wire x c} (j : Wire a b) (h : Wire b c)
    (move : ProofTrack p p') (child : ProofTrack u u')
    (select : ProofTrack (.seq p j) u) (select' : ProofTrack (.seq p' j) u')
    (end' : ProofTrack (.seq u' h) w) (finish : ProofTrack (.seq u h) w)
    (face : Cell (seqLeftTrack j move ⊙ select') (select ⊙ child))
    (tail : Cell (seqLeftTrack h child ⊙ end') finish) :
    Cell (seqLeftTrack (.seq j h) move ⊙
      (.inv (alpha p' j h) ⊙ (seqLeftTrack h select' ⊙ end')))
      (.inv (alpha p j h) ⊙ (seqLeftTrack h select ⊙ finish)) := by
  have one : Cell (seqLeftTrack (.seq j h) move ⊙
      (.inv (alpha p' j h) ⊙ (seqLeftTrack h select' ⊙ end')))
      (.inv (alpha p j h) ⊙ (seqLeftTrack h (seqLeftTrack j move ⊙ select') ⊙ end')) := by
    four_rewrite_ctx (postfixInverse move j h)
  have two : Cell (.inv (alpha p j h) ⊙ (seqLeftTrack h (seqLeftTrack j move ⊙ select') ⊙ end'))
      (.inv (alpha p j h) ⊙ (seqLeftTrack h (select ⊙ child) ⊙ end')) := by
    exact Four.comp (.refl _) (Four.comp (whisker (.seqLeft h) face) (.refl _))
  refine one.trans (two.trans ?_)
  four_rewrite_ctx tail

open DistributionComposition

/-- Assemble the two branch squares. The same first-stage change acts in
both branches, even if either branch drops or repeats some slots. -/
def paste {x a b c : Shape Atom} {p p' : Wire x a} {g : Wire a (.pair b c)}
    {l l' : Wire a b} {r r' : Wire a c} {u : Wire x b} {v : Wire x c}
    (move : ProofTrack p p') (expand : Step g (fork l r))
    (left : ProofTrack l l') (right : ProofTrack r r')
    (tl : ProofTrack (.seq p' l') u) (tr : ProofTrack (.seq p' r') v)
    (nl : ProofTrack (.seq p l) u) (nr : ProofTrack (.seq p r) v)
    (first : Cell (seqLeftTrack l move ⊙ (seqRightTrack p' left ⊙ tl)) nl)
    (second : Cell (seqLeftTrack r move ⊙ (seqRightTrack p' right ⊙ tr)) nr) :
    Cell (seqLeftTrack g move ⊙ (seqRightTrack p' (.step expand ⊙ forkTracks left right) ⊙
      (distribute p' l' r' ⊙ forkTracks tl tr)))
      (seqRightTrack p (.step expand) ⊙ (distribute p l r ⊙ forkTracks nl nr)) := by
  have one : Cell (seqLeftTrack g move ⊙ (seqRightTrack p' (.step expand ⊙ forkTracks left right) ⊙
      (distribute p' l' r' ⊙ forkTracks tl tr)))
      (seqRightTrack p (.step expand) ⊙ (seqLeftTrack (fork l r) move ⊙
        (argumentFirst p' left right ⊙ forkTracks tl tr))) := by
    four_rewrite_ctx (SubstitutionUnit.exchangeStep move expand)
  have two : Cell (seqRightTrack p (.step expand) ⊙ (seqLeftTrack (fork l r) move ⊙
        (argumentFirst p' left right ⊙ forkTracks tl tr)))
      (seqRightTrack p (.step expand) ⊙ (prefixFirst move l r ⊙
        (forkTracks (seqRightTrack p' left) (seqRightTrack p' right) ⊙ forkTracks tl tr))) := by
    four_rewrite_ctx (arguments p' left right)
  let kl := seqRightTrack p' left ⊙ tl
  let kr := seqRightTrack p' right ⊙ tr
  have three : Cell (forkTracks (seqLeftTrack l move) (seqLeftTrack r move) ⊙
        (forkTracks (seqRightTrack p' left) (seqRightTrack p' right) ⊙ forkTracks tl tr))
      (forkTracks nl nr) :=
    (Four.comp (.refl _) (forkComp _ _ _ _).symm).trans
      ((forkComp _ kl _ kr).symm.trans (forkCells first second))
  refine one.trans (two.trans (Four.comp (.refl _) ?_))
  exact (Four.comp (prefixPath move l r) (.refl _)).trans
    ((Four.assoc _ _ _).trans (Four.comp (.refl _) three))


/-- The two endpoint transports used in a single branch of the fused path. -/
def adjust (s : Side) (e : Shape Atom) {a b c d : Shape Atom}
    (f : Layout a b) (h : Layout b c) (other : Layout (domain s a e) d) :=
  correction s e f h ⊙ ProjectedSubstitution.correction s
    (mapLayout s e (a := a) f) other h

theorem adjust_count (s : Side) (e : Shape Atom) {a b c d : Shape Atom}
    (f : Layout a b) (h : Layout b c) (other : Layout (domain s a e) d) :
    stepCount (adjust s e f h other) = 0 :=
  congrArg₂ Nat.add (correction_count s e f h)
    (ProjectedSubstitution.correction_count s (mapLayout s e (a := a) f) other h)

def fused (s : Side) (e : Shape Atom) {a b c d : Shape Atom}
    (f : Layout a b) (h : Layout b c) (other : Layout (domain s a e) d)
    {p : Wire (domain s a e) (domain s b d)}
    (beta : ProofTrack (.seq p (projection s b d)) (.seq (projection s a e) (reify f))) :=
  .inv (alpha p (projection s b d) (reify h)) ⊙ (seqLeftTrack (reify h) beta ⊙
    (alpha (projection s a e) (reify f) (reify h) ⊙
      (seqRightTrack (projection s a e) (seqNormal f h).toTrack ⊙
        ((lift s e (a := a) (substitute f h)).toTrack ⊙ adjust s e f h other))))

def branch (s : Side) (e : Shape Atom) {a b c d : Shape Atom}
    (f : Layout a b) (h : Layout b c) (other : Layout (domain s a e) d)
    {p : Wire (domain s a e) (domain s b d)}
    (beta : ProofTrack (.seq p (projection s b d)) (.seq (projection s a e) (reify f)))
    (move : ProofTrack p (reify (ProjectedSubstitution.parent s
      (mapLayout s e (a := a) f) other)))
    (face : Cell (seqLeftTrack (projection s b d) move ⊙
      ProjectedSubstitution.beta s (mapLayout s e (a := a) f) other)
      (beta ⊙ (lift s e (a := a) f).toTrack)) :
    Cell (seqLeftTrack (.seq (projection s b d) (reify h)) move ⊙
      ProjectedSubstitution.first s (mapLayout s e (a := a) f) other h)
      (fused s e f h other beta) := by
  let lf := mapLayout s e (a := a) f
  let corr := ProjectedSubstitution.correction s lf other h
  let finish := alpha (projection s a e) (reify f) (reify h) ⊙
      (seqRightTrack (projection s a e) (seqNormal f h).toTrack ⊙
        ((lift s e (a := a) (substitute f h)).toTrack ⊙ adjust s e f h other))
  have tail : Cell (seqLeftTrack (reify h) (lift s e (a := a) f).toTrack ⊙
      ((seqNormal lf h).toTrack ⊙ corr)) finish := by
    refine Four.trans (Four.assoc _ _ _).symm
      (Four.trans (Four.comp (liftCompare s e f h) (.refl corr)) ?_)
    four_assoc_ctx
  exact (Four.comp (.refl _) (ProjectedSubstitution.compare s lf other h)).trans
    (slide (projection s b d) (reify h) move (lift s e (a := a) f).toTrack
      beta (ProjectedSubstitution.beta s lf other)
      ((seqNormal lf h).toTrack ⊙ corr) finish face tail)


/-- Horizontal composition on typed layouts uses the existing prefix lifts. -/
def tensorLayout {a b d e : Shape Atom} (f : Layout a b) (g : Layout d e) :
    Layout (.pair a d) (.pair b e) :=
  (mapLayout .left d (a := a) f, mapLayout .right a (a := d) g)

def expandTensor {a b d e : Shape Atom} (f : Layout a b) (g : Layout d e) :
    ProofTrack (.tensor (reify f) (reify g)) (reify (tensorLayout f g)) :=
  .step (.root (.tensorExpand (reify f) (reify g))) ⊙
    forkTracks (lift .left d (a := a) f).toTrack (lift .right a (a := d) g).toTrack

/-- Normalize each tensor of already reified layouts, then run seqNormal. -/
def separate {a b c d e j : Shape Atom} (f : Layout a b) (g : Layout d e)
    (h : Layout b c) (k : Layout e j) :=
  seqLeftTrack (.tensor (reify h) (reify k)) (expandTensor f g) ⊙
    (seqRightTrack (reify (tensorLayout f g)) (expandTensor h k) ⊙
      (seqNormal (tensorLayout f g) (tensorLayout h k)).toTrack)

/-- Expand both tensors and distribute. Project each raw branch and
contract its internal substitution before lifting the result. -/
def together {a b c d e j : Shape Atom} (f : Layout a b) (g : Layout d e)
    (h : Layout b c) (k : Layout e j) :=
  let l := Wire.seq (fst a d) (reify f)
  let r := Wire.seq (snd a d) (reify g)
  seqLeftTrack (.tensor (reify h) (reify k))
      (.step (.root (.tensorExpand (reify f) (reify g)))) ⊙
    (seqRightTrack (fork l r) (.step (.root (.tensorExpand (reify h) (reify k)))) ⊙
      (distribute (fork l r) (.seq (fst b e) (reify h)) (.seq (snd b e) (reify k)) ⊙
        forkTracks
          (fused .left d f h (mapLayout .right a (a := d) g) (p := fork l r)
            (.step (.root (.betaFst l r))))
          (fused .right a g k (mapLayout .left d (a := a) f) (p := fork l r)
            (.step (.root (.betaSnd l r))))))

/-- Interchange comparison on arbitrary reified components. The witness
uses just the existing 31-form presentation. -/
def interchange {a b c d e j : Shape Atom} (f : Layout a b) (g : Layout d e)
    (h : Layout b c) (k : Layout e j) :
    Cell (separate f g h k) (together f g h k) := by
  let l := Wire.seq (fst a d) (reify f)
  let r := Wire.seq (snd a d) (reify g)
  let lf := (lift .left d (a := a) f).toTrack
  let rg := (lift .right a (a := d) g).toTrack
  let move := forkTracks lf rg
  let t := tensorLayout f g
  let ll := mapLayout .left d (a := a) f
  let rr := mapLayout .right a (a := d) g
  have one := branch .left d f h rr (p := fork l r) (.step (.root (.betaFst l r))) move
    (oldLift (ProjectedTrackNaturality.fstBoth lf rg))
  have two := branch .right a g k ll (p := fork l r) (.step (.root (.betaSnd l r))) move
    (oldLift (ProjectedTrackNaturality.sndBoth lf rg))
  have square := paste move (.root (.tensorExpand (reify h) (reify k)))
    (lift .left e (a := b) h).toTrack (lift .right b (a := e) k).toTrack
    (seqNormal t (mapLayout .left e (a := b) h)).toTrack
    (seqNormal t (mapLayout .right b (a := e) k)).toTrack
    _ _ one two
  refine Four.trans ?_ (Four.comp (.refl (seqLeftTrack (.tensor (reify h) (reify k))
    (.step (.root (.tensorExpand (reify f) (reify g)))))) square)
  four_assoc_ctx


open ObservationCoherence

/-- Counts of rewrite leaves only. They exclude higher cells and machine costs. -/
def liftCost : Shape Atom → Nat
  | .atom _ => 0
  | .unit => 1
  | .pair b c => 1 + (liftCost b + liftCost c)

def depth {x : Atom} : {a : Shape Atom} → Slot a x → Nat
  | _, .here _ => 0
  | _, .left i => 1 + depth i
  | _, .right i => 1 + depth i

def seqCost {b : Shape Atom} : {c : Shape Atom} → Layout b c → Nat
  | .atom _, i => 1 + 2 * depth i
  | .unit, _ => 1
  | .pair _ _, p => 1 + (seqCost p.1 + seqCost p.2)

theorem forkCost {a b c : Shape Atom} {p p' : Wire a b} {q q' : Wire a c}
    (l : ProofTrack p p') (r : ProofTrack q q') :
    stepCount (forkTracks l r) = stepCount l + stepCount r :=
  SubstitutionUnit.fork_count l r

theorem lift_count (s : Side) (e : Shape Atom) {a b : Shape Atom} (f : Layout a b) :
    stepCount (lift s e (a := a) f).toTrack = liftCost b := by
  induction b with
  | atom | unit => cases s <;> rfl
  | pair b c ih₁ ih₂ =>
      obtain ⟨l, r⟩ := f
      rw [liftPair s e l r]
      change 1 + (0 + stepCount (forkTracks (lift s e (a := a) l).toTrack
        (lift s e (a := a) r).toTrack)) = _
      rw [forkCost, ih₁, ih₂, Nat.zero_add]
      rfl

theorem select_count {a b : Shape Atom} (f : Layout a b) {x : Atom} (i : Slot b x) :
    stepCount (selectNormal f i).toTrack = 1 + 2 * depth i := by
  induction i with
  | here => rfl
  | left i ih =>
      change 1 + ((1 + 0) + stepCount (selectNormal f.1 i).toTrack) = 1 + 2 * (1 + depth i)
      rw [ih]
      omega
  | right i ih =>
      change 1 + ((1 + 0) + stepCount (selectNormal f.2 i).toTrack) = 1 + 2 * (1 + depth i)
      rw [ih]
      omega

theorem seq_count {a b c : Shape Atom} (f : Layout a b) (g : Layout b c) :
    stepCount (seqNormal f g).toTrack = seqCost g := by
  induction c with
  | atom => exact select_count f g
  | unit => rfl
  | pair c d ih₁ ih₂ =>
      change 1 + (0 + stepCount (forkTracks (seqNormal f g.1).toTrack
        (seqNormal f g.2).toTrack)) = _
      rw [forkCost, ih₁, ih₂, Nat.zero_add]
      rfl

theorem embed_cost (s : Side) (e : Shape Atom) {a b : Shape Atom} (f : Layout a b) :
    seqCost (mapLayout s e (a := a) f) = seqCost f + 2 * atomCount b := by
  induction b with
  | atom =>
      cases s <;> change 1 + 2 * (1 + depth f) = 1 + 2 * depth f + 2 * 1 <;> omega
  | unit => rfl
  | pair b c ih₁ ih₂ =>
      change 1 + (seqCost (mapLayout s e (a := a) f.1) +
        seqCost (mapLayout s e (a := a) f.2)) =
        1 + (seqCost f.1 + seqCost f.2) + 2 * (atomCount b + atomCount c)
      rw [ih₁, ih₂]
      omega


/-- An exact tradeoff: the fused side has fewer rewrite leaves precisely
when the excess term on the right exceeds six. -/
theorem interchange_count {a b c d e j : Shape Atom} (f : Layout a b) (g : Layout d e)
    (h : Layout b c) (k : Layout e j) :
    stepCount (separate f g h k) + 6 =
      stepCount (together f g h k) + liftCost b + liftCost e + 2 * (atomCount c + atomCount j) := by
  simp only [separate, together, expandTensor, distribute, seqLeftTrack,
    seqRightTrack, stepCount, stepCount_map, seq_count]
  erw [forkCost, forkCost, forkCost]
  simp only [fused, alpha, seqLeftTrack, seqRightTrack, stepCount]
  repeat' first
    | erw [stepCount_map]
    | erw [seq_count]
    | erw [lift_count]
    | erw [adjust_count]
    | erw [stepCount]
  have cost : seqCost (tensorLayout h k) =
      1 + ((seqCost h + 2 * atomCount c) + (seqCost k + 2 * atomCount j)) := by
    change 1 + (seqCost (mapLayout .left e (a := b) h) +
      seqCost (mapLayout .right b (a := e) k)) = _
    rw [embed_cost, embed_cost]
  rw [cost]
  omega

theorem prefer_together_iff {a b c d e j : Shape Atom} (f : Layout a b) (g : Layout d e)
    (h : Layout b c) (k : Layout e j) :
    stepCount (together f g h k) < stepCount (separate f g h k) ↔
      6 < liftCost b + liftCost e + 2 * (atomCount c + atomCount j) := by
  have bound := interchange_count f g h k
  omega

end ExpansionCritical.Horizontal
end Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher
