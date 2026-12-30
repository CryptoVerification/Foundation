module

public import Foundation.Crypto.Logic.Polygraph.ResearchMixedObstruction

/-!
# The exact cost of preserving assumptions in a family of wheels

Each rim edge is unconditional. Every spoke needs the same extra label.
We measure the largest side of any generating comparison used, counting
original steps. The lower bounds quantify over all higher presentations.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel
open Foundation.Logic.Polygraph

abbrev Obj := Circuit sig .unit .unit
def hub (n : Nat) : Obj := raw n (n+1)

def wheel : Index id ⊕ Index id → Relator sig
  | .inl i => catalog id i
  | .inr i => { inputs := .unit, outputs := .unit, left := raw i.1 i.2.val,
                right := hub i.1, extra := {()}, balanced := rfl }

abbrev Path {a b} (x y : Circuit sig a b) := RewriteTrack (relators := rules wheel) x y
variable {a b : Port sig} {x y : Circuit sig a b}
local infixr:70 " ⊙ " => Track.comp

def len {a b : Port sig} : {x y : Circuit sig a b} → Path x y → Nat
  | _, _, .refl _ => 0
  | _, _, .step _ => 1
  | _, _, .comp p q => len p + len q
  | _, _, .inv p => len p

def advance (n : Nat) (s : Step (rules wheel) x y) : Int := by
  cases s with
  | root r => cases r with
    | rule label => cases label with
      | inl j => cases j with
        | inl i => exact if n = i.1 then 1 else 0
        | inr => exact 0
      | inr => exact 0
  | _ => exact 0

def turns (n : Nat) {a b : Port sig} : {x y : Circuit sig a b} → Path x y → Int
  | _, _, .refl _ => 0
  | _, _, .step s => advance n s
  | _, _, .comp p q => turns n p + turns n q
  | _, _, .inv p => -turns n p

/-- Detect a top-level spoke even when assumptions are allowed. -/
def central {a b : Port sig} : Circuit sig a b → Prop
  | .box (m,j) => j = m + 1
  | _ => False

def Regular (n : Nat) (x y : Circuit sig a b) (v : Int) : Prop :=
  (central x ↔ central y) ∧ pos n x + v ≡ pos n y [ZMOD ((n + 1 : Nat) : Int)]

theorem step_classify (n : Nat) (s : Step (rules wheel) x y) :
    -1 ≤ advance n s ∧ advance n s ≤ 1 ∧
      (Regular n x y (advance n s) ∨
        (() ∈ s.support ∧ advance n s = 0 ∧ ¬ (central x ↔ central y))) := by
  cases s with
  | root r =>
    cases r with
    | rule label =>
      cases label with
      | inr w =>
        cases w
        exact ⟨show (-1 : Int) ≤ 0 by decide, show (0 : Int) ≤ 1 by decide, .inl ⟨Iff.rfl, Int.ModEq.refl _⟩⟩
      | inl j =>
        cases j with
        | inl i =>
          have old := step_value id n (.root (.rule (relators := rules (catalog id)) (.inl i)))
          refine ⟨old.1, old.2.1, .inl ⟨?_, old.2.2⟩⟩
          change (i.2.val % (i.1 + 1) = i.1 + 1) ↔ ((i.2.val + 1) % (i.1 + 1) = i.1 + 1)
          have h := Nat.mod_lt i.2.val (Nat.succ_pos i.1)
          have k := Nat.mod_lt (i.2.val+1) (Nat.succ_pos i.1)
          exact iff_of_false h.ne k.ne
        | inr i =>
          refine ⟨show (-1 : Int) ≤ 0 by decide, show (0 : Int) ≤ 1 by decide,
            .inr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self ()), rfl, ?_⟩⟩
          intro h
          exact i.2.isLt.ne (h.mpr rfl)
  | _ => exact ⟨show (-1 : Int) ≤ 0 by decide, show (0 : Int) ≤ 1 by decide,
               .inl ⟨Iff.rfl, Int.ModEq.refl _⟩⟩

theorem bound (n : Nat) (p : Path x y) :
    -(len p : Int) ≤ turns n p ∧ turns n p ≤ len p := by
  induction p with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | step s => exact ⟨(step_classify n s).1, (step_classify n s).2.1⟩
  | _ => simp only [len, turns, Nat.cast_add]; omega

theorem zero {p : Path x y} (h : len p = 0) : x = y := by
  induction p with
  | refl => rfl
  | step => cases h
  | comp _ _ ih jh => rw [len] at h; exact (ih (by omega)).trans (jh (by omega))
  | inv _ ih => exact (ih h).symm

theorem clean_regular (n : Nat) (p : Path x y) (h : () ∉ RewriteTrack.support p) :
    Regular n x y (turns n p) := by
  induction p with
  | refl => exact ⟨Iff.rfl, by rw [turns, add_zero]⟩
  | step s => exact (step_classify n s).2.2.resolve_right (fun k => h k.1)
  | inv p ih =>
    have k := ih h
    exact ⟨k.1.symm, by simpa only [turns, add_neg_cancel_right] using
      k.2.symm.add_right (-(turns n p))⟩
  | comp p q ih jh =>
    simp only [RewriteTrack.support, Finset.mem_union, not_or] at h
    exact ⟨(ih h.1).1.trans (jh h.2).1, by
      rw [turns, ← add_assoc]
      exact ((ih h.1).2.add_right _).trans (jh h.2).2⟩

theorem classify (n : Nat) (p : Path x y)
    (h : len p ≤ 1) :
    Regular n x y (turns n p) ∨ (turns n p = 0 ∧ ¬ (central x ↔ central y)) := by
  induction p with
  | refl => exact .inl ⟨Iff.rfl, by rw [turns, add_zero]⟩
  | step s => exact (step_classify n s).2.2.imp_right And.right
  | inv p ih =>
    rw [turns]
    rcases ih h with k | ⟨e, k⟩
    · exact .inl ⟨k.1.symm, by simpa only [add_neg_cancel_right] using k.2.symm.add_right (-(turns n p))⟩
    · exact .inr ⟨by omega, fun t => k t.symm⟩
  | comp p q ih jh =>
    rw [len] at h
    rw [turns]
    have hp := bound n p
    have hq := bound n q
    by_cases a : len p = 0
    · cases zero a
      rw [show turns n p = 0 by omega, zero_add]
      exact jh (by omega)
    by_cases b : len q = 0
    · cases zero b
      rw [show turns n q = 0 by omega, add_zero]
      exact ih (by omega)
    omega

theorem short_equal (n : Nat) (p q : Path x y) (size : len p + len q ≤ n)
    (h : (() ∉ RewriteTrack.support p ∧ () ∉ RewriteTrack.support q) ∨
      (len p ≤ 1 ∧ len q ≤ 1)) : turns n p = turns n q := by
  have same : (Regular n x y (turns n p) ∧ Regular n x y (turns n q)) ∨
      (turns n p = 0 ∧ turns n q = 0) := by
    rcases h with clean | small
    · exact .inl ⟨clean_regular n p clean.1, clean_regular n q clean.2⟩
    rcases classify n p small.1 with hp | hp <;> rcases classify n q small.2 with hq | hq
    · exact .inl ⟨hp, hq⟩
    · exact False.elim (hq.2 hp.1)
    · exact False.elim (hp.2 hq.1)
    · exact .inr ⟨hp.1, hq.1⟩
  rcases same with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · have d := (hp.2.trans hq.2.symm).add_left_cancel' (pos n x)
    have bp := bound n p
    have bq := bound n q
    have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d.dvd (by omega)
    omega
  · exact hp.trans hq.symm

variable {P : HigherBasis (rules wheel)}

def width {a b : Port sig} : {x y : Circuit sig a b} →
    {p q : Path x y} → PresentedCell P p q → Nat
  | _, _, p, q, .generator _ => max (len p) (len q)
  | _, _, _, _, .symm c | _, _, _, _, .inverse c => width c
  | _, _, _, _, .trans c d | _, _, _, _, .comp c d => max (width c) (width d)
  | _, _, _, _, _ => 0

theorem invariant (n : Nat) {p q : Path x y} (c : PresentedCell P p q)
    (size : 2 * width c ≤ n)
    (h : () ∉ PresentedCell.support c ∨ width c ≤ 1) : turns n p = turns n q := by
  induction c with
  | generator g =>
    rw [width] at size h
    apply short_equal n _ _ (by omega)
    rcases h with clean | small
    · exact .inl ⟨fun hp => clean ((P.covered g).1 hp), fun hq => clean ((P.covered g).2 hq)⟩
    · exact .inr (by omega)
  | trans _ _ ih jh | comp _ _ ih jh =>
    simp only [PresentedCell.support, Finset.mem_union, not_or, width] at h
    rw [width] at size
    have l := ih (by omega) (h.imp And.left (by omega))
    have r := jh (by omega) (h.imp And.right (by omega))
    first | omega | simp only [turns]; omega
  | symm _ ih | inverse _ ih =>
    have l := ih size h
    first | omega | simp only [turns]; omega
  | _ => first | omega | simp only [turns]; omega

/-- The rim has length 2(m+2). -/
def index (m : Nat) := 2*m+3

def edge (n i : Nat) (h : i < n+1) : Path (node n i) (node n (i+1)) :=
  .step (.root (.rule (relators := rules wheel) (.inl (.inl ⟨n,i,h⟩))))

def segment (n i : Nat) : (t : Nat) → i+t ≤ n+1 → Path (node n i) (node n (i+t))
  | 0, _ => .refl _
  | t+1, h => segment n i t (by omega) ⊙ edge n (i+t) h

theorem segment_stats (n i t : Nat) (h : i+t ≤ n+1) :
    len (segment n i t h) = t ∧ turns n (segment n i t h) = t ∧
      RewriteTrack.support (segment n i t h) = ∅ := by
  induction t with
  | zero => exact ⟨rfl, by simp [segment, turns], rfl⟩
  | succ t ih =>
    obtain ⟨l,v,s⟩ := ih (by omega)
    rw [segment, len, turns, RewriteTrack.support, l, v, s]
    have he : RewriteTrack.support (edge n (i+t) h) = ∅ := by
      change (∅ : Finset Unit) ∪ ∅ ∪ ∅ = ∅
      simp
    rw [he, Finset.empty_union]
    change _ ∧ (t : Int) + (if n = n then 1 else 0) = _ ∧ _
    simp [edge, len]

theorem seam (m : Nat) : node (index m) 0 = node (index m) (0+(m+2)+(m+2)) := by
  rw [show 0+(m+2)+(m+2) = index m + 1 by unfold index; omega]
  exact congrArg (raw (index m)) ((Nat.zero_mod _).trans (Nat.mod_self _).symm)

abbrev start (m : Nat) := node (index m) 0
abbrev mid (m : Nat) := node (index m) (0+(m+2))
abbrev finish (m : Nat) := node (index m) (0+(m+2)+(m+2))

def first (m : Nat) : Path (start m) (mid m) :=
  segment (index m) 0 (m+2) (by unfold index; omega)

def last (m : Nat) : Path (mid m) (finish m) :=
  segment (index m) (0+(m+2)) (m+2) (by unfold index; omega)

def back (m : Nat) : Path (start m) (mid m) :=
  Track.ofEq (seam m) ⊙ .inv (last m)


theorem eq_stats (n : Nat) (e : x = y) :
    len (Track.ofEq (R := fun u v => Step (rules wheel) u v) e) = 0 ∧
    turns n (Track.ofEq e) = 0 ∧
    RewriteTrack.support (relators := rules wheel) (Track.ofEq e) = x.needs := by
  cases e
  exact ⟨rfl, rfl, rfl⟩

theorem rim_stats (m : Nat) :
    len (first m) = m+2 ∧ len (back m) = m+2 ∧
    RewriteTrack.support (first m) ∪ RewriteTrack.support (back m) = ∅ ∧
    turns (index m) (first m) ≠ turns (index m) (back m) := by
  obtain ⟨l,v,s⟩ := segment_stats (index m) 0 (m+2) (by unfold index; omega)
  obtain ⟨l',v',s'⟩ := segment_stats (index m) (0+(m+2)) (m+2) (by unfold index; omega)
  obtain ⟨l0,v0,s0⟩ := eq_stats (index m) (seam m)
  have h : (start m).needs = ∅ := rfl
  unfold first back last
  simp only [len, turns, RewriteTrack.support, l, v, s, l', v', s', l0, v0, s0]
  change _ ∧ _ ∧ ∅ ∪ ((start m).needs ∪ ∅) = ∅ ∧ _
  rw [h]
  simp
  omega

/-- Independent of how the generators and their requirements were chosen. -/
theorem lower (m : Nat) (c : PresentedCell P (first m) (back m)) :
    2 ≤ width c ∧ (() ∉ PresentedCell.support c → m+2 ≤ width c) := by
  have different := (rim_stats m).2.2.2
  constructor
  · by_contra! h
    exact different (invariant _ c (by unfold index; omega) (.inr (by omega)))
  · intro clean
    by_contra! h
    exact different (invariant _ c (by unfold index; omega) (.inl clean))

def spokeRaw (n i : Nat) (h : i < n+1) : Path (raw n i) (hub n) :=
  .step (.root (.rule (relators := rules wheel)
    (.inl (.inr ⟨n, i, h⟩))))

def spoke (n i : Nat) : Path (node n i) (hub n) :=
  spokeRaw n (i % (n+1)) (Nat.mod_lt _ (Nat.succ_pos _))

/-- A polygon and a fan of triangles in one fixed presentation. -/
inductive Shape : {a b : Port sig} → {x y : Circuit sig a b} → Path x y → Path x y → Type where
  | polygon (m : Nat) : Shape (first m) (back m)
  | triangle (n i : Nat) (h : i < n+1) :
      Shape (edge n i h ⊙ spoke n (i+1)) (spoke n i)

def basis : HigherBasis (rules wheel) where
  Generator := Shape
  requirements := fun {_ _ _ _ p q} _ => RewriteTrack.support p ∪ RewriteTrack.support q
  covered := fun _ => ⟨Finset.subset_union_left, Finset.subset_union_right⟩

abbrev Cell {a b} {x y : Circuit sig a b} (p q : Path x y) := PresentedCell basis p q

def direct (m : Nat) : Cell (first m) (back m) := .generator (.polygon m)

theorem direct_stats (m : Nat) :
    width (direct m) = m+2 ∧ PresentedCell.support (direct m) = ∅ := by
  refine ⟨?_, (rim_stats m).2.2.1⟩
  change max (len (first m)) (len (back m)) = m+2
  rw [(rim_stats m).1, (rim_stats m).2.1, max_self]

def fan (n i : Nat) : (t : Nat) → (h : i+t ≤ n+1) →
    Cell (segment n i t h ⊙ spoke n (i+t)) (spoke n i)
  | 0, _ => .leftUnit _
  | t+1, h => .trans (.assoc _ _ _)
      (.trans (.comp (.refl _) (.generator (.triangle n (i+t) h))) (fan n i t (by omega)))

theorem fan_width (n i t : Nat) (h : i+t ≤ n+1) : width (fan n i t h) ≤ 2 := by
  induction t with
  | zero => change 0 ≤ 2; decide
  | succ t ih =>
    change max 0 (max (max 0 (max (1+1) 1)) (width (fan n i t (by omega)))) ≤ 2
    exact max_le (by decide) (max_le (by decide) (ih _))


/-- Crossing the index seam only uses a groupoid unit law. -/
def closeRaw (n i j : Nat) (hi : i < n+1) (hj : j < n+1) (h : i = j)
    (e : raw n i = raw n j) :
    Cell (Track.ofEq e ⊙ spokeRaw n j hj) (spokeRaw n i hi) := by
  subst j
  exact .leftUnit _

theorem close_width (n i j : Nat) (hi : i < n+1) (hj : j < n+1) (h : i = j)
    (e : raw n i = raw n j) : width (closeRaw n i j hi hj h e) = 0 := by
  subst j
  rfl

variable {u v w z : Obj}

def reverse {p : Path u v} {s : Path v w} {t : Path u w}
    (c : Cell (p ⊙ s) t) : Cell (.inv p ⊙ t) s :=
  .trans (.comp (.refl _) c.symm) (.trans (.symm (.assoc _ _ _))
    (.trans (.comp (.leftInv _) (.refl _)) (.leftUnit _)))

def join {p : Path u v} {q : Path v w} {r : Path w z} {s : Path v z} {t : Path u z}
    (c : Cell (p ⊙ s) t) (d : Cell (q ⊙ r) s) : Cell ((p ⊙ q) ⊙ r) t :=
  .trans (.assoc _ _ _) (.trans (.comp (.refl _) d) c)

def factor {p : Path u v} {s : Path v w} {t : Path u w}
    (c : Cell (p ⊙ s) t) : Cell p (t ⊙ .inv s) :=
  .trans (.symm (.rightUnit _)) (.trans (.comp (.refl _) (.symm (.rightInv _)))
    (.trans (.symm (.assoc _ _ _)) (.comp c (.refl _))))

def close (m : Nat) : Cell (Track.ofEq (seam m) ⊙ spoke (index m) (0+(m+2)+(m+2)))
    (spoke (index m) 0) :=
  closeRaw (index m) _ _ (Nat.mod_lt 0 (Nat.succ_pos _))
    (Nat.mod_lt (0+(m+2)+(m+2)) (Nat.succ_pos _))
    (by rw [show 0+(m+2)+(m+2) = index m + 1 by unfold index; omega]
        exact (Nat.zero_mod _).trans (Nat.mod_self _).symm) (seam m)

/-- Both halves factor through the same two spokes. -/
def triangles (m : Nat) : Cell (first m) (back m) :=
  .trans (factor (fan (index m) 0 (m+2) (by unfold index; omega)))
    (.symm (factor (join (close m)
      (reverse (fan (index m) (0+(m+2)) (m+2) (by unfold index; omega))))))

theorem triangles_width (m : Nat) : width (triangles m) = 2 := by
  apply Nat.le_antisymm _ (lower m _).1
  have a := fan_width (index m) 0 (m+2) (by unfold index; omega)
  have b := fan_width (index m) (0+(m+2)) (m+2) (by unfold index; omega)
  simp only [triangles, factor, join, reverse, width, max_le_iff]
  repeat' first | assumption | decide | apply And.intro
  unfold close
  erw [close_width]
  decide

theorem triangles_support (m : Nat) :
    PresentedCell.support (triangles m) = {()} := by
  -- The first factor inserts the middle spoke followed by its inverse.
  have e : () ∈ PresentedCell.support (triangles m) := by
    change () ∈ _ ∪ _
    apply Finset.mem_union_left
    change () ∈ _ ∪ _
    apply Finset.mem_union_right
    change () ∈ _ ∪ _
    apply Finset.mem_union_left
    change () ∈ _ ∪ _
    apply Finset.mem_union_right
    exact Finset.mem_union_right _ (Finset.mem_singleton_self ())
  ext i
  cases i
  exact iff_of_true e (Finset.mem_singleton_self ())

/-- Feasibility is necessary in *any* presentation on these steps. -/
theorem necessary (m k : Nat) (allowed : Finset Unit)
    (c : PresentedCell P (first m) (back m))
    (ok : PresentedCell.support c ⊆ allowed) (small : width c ≤ k) :
    m+2 ≤ k ∨ (() ∈ allowed ∧ 2 ≤ k) := by
  obtain ⟨bound2, boundM⟩ := lower m c
  by_cases h : () ∈ allowed
  · exact .inr ⟨h, bound2.trans small⟩
  · exact .inl ((boundM (fun e => h (ok e))).trans small)

/-- Prefer the unconditional proof whenever it fits. A negative answer
rules out every presentation on the original steps. -/
inductive Result (m k : Nat) (allowed : Finset Unit) where
  | found (c : Cell (first m) (back m)) (ok : PresentedCell.support c ⊆ allowed)
      (small : width c ≤ k)
  | impossible (proof : ∀ (Q : HigherBasis (rules wheel))
      (c : PresentedCell Q (first m) (back m)), PresentedCell.support c ⊆ allowed → k < width c)

def solve (m k : Nat) (allowed : Finset Unit) : Result m k allowed :=
  if large : m+2 ≤ k then
    .found (direct m) (by rw [(direct_stats m).2]; exact Finset.empty_subset _)
      (by rw [(direct_stats m).1]; exact large)
  else if cheap : () ∈ allowed ∧ 2 ≤ k then
    .found (triangles m) (by rw [triangles_support]; exact Finset.singleton_subset_iff.mpr cheap.1)
      (by rw [triangles_width]; exact cheap.2)
  else
    .impossible (fun _ c ok => Nat.lt_of_not_ge fun small =>
      (necessary m k allowed c ok small).elim large cheap)

/-- An exact feasibility test for the two budgets on this family. -/
theorem feasible_iff (m k : Nat) (allowed : Finset Unit) :
    (∃ c : Cell (first m) (back m), PresentedCell.support c ⊆ allowed ∧ width c ≤ k) ↔
      m+2 ≤ k ∨ (() ∈ allowed ∧ 2 ≤ k) := by
  constructor
  · rintro ⟨c, ok, small⟩
    exact necessary m k allowed c ok small
  · rintro (large | ⟨h, small⟩)
    · exact ⟨direct m, by rw [(direct_stats m).2]; exact Finset.empty_subset _,
        by rw [(direct_stats m).1]; exact large⟩
    · exact ⟨triangles m, by rw [triangles_support]; exact Finset.singleton_subset_iff.mpr h,
        by rw [triangles_width]; exact small⟩

/-- For every proposed uniform bound there are two assumption-free tracks
for which every presentation fails at that bound without the guard. -/
theorem separation (k : Nat) :
    RewriteTrack.support (first k) ∪ RewriteTrack.support (back k) = ∅ ∧
    (∀ (Q : HigherBasis (rules wheel)) (c : PresentedCell Q (first k) (back k)),
      width c ≤ k → () ∈ PresentedCell.support c) ∧
    (∃ c : Cell (first k) (back k), width c = 2 ∧ PresentedCell.support c = {()}) ∧
    (∃ c : Cell (first k) (back k), width c = k+2 ∧ PresentedCell.support c = ∅) := by
  refine ⟨(rim_stats k).2.2.1, ?_, ⟨triangles k, triangles_width k, triangles_support k⟩,
    ⟨direct k, direct_stats k⟩⟩
  intro Q c small
  by_contra clean
  have h := (lower k c).2 clean
  omega

open Foundation.Probability
open CryptoLogic.Polygraph.Experiment.GameCoherence.Requirements

/-- The guard has semantic content: only the hub acts by f. -/
noncomputable def machine (f : Bool → Bool) :
    Stateful.Model sig (fun _ => f = id) (fun _ => Unit) Bool where
  box label _ state input :=
    PMF.pure ((if label.2 = label.1 + 1 then f state else state), input)

noncomputable def model (f : Bool → Bool) :
    Stateful.CheckedModel (rules wheel) (fun _ => f = id) (fun _ => Unit) Bool :=
  checked (original := wheel) {
    base := machine f
    localSound := by
      intro label valid state input
      cases label with
      | inl i =>
        have a : i.2.val % (i.1 + 1) ≠ i.1 + 1 := (Nat.mod_lt _ (Nat.succ_pos _)).ne
        have b : (i.2.val+1) % (i.1 + 1) ≠ i.1 + 1 := (Nat.mod_lt _ (Nat.succ_pos _)).ne
        simp [wheel, catalog, node, Stateful.evaluate, machine, a, b]
        rfl
      | inr i =>
        have ok : f = id := valid () (Finset.mem_union_right _ (Finset.mem_singleton_self ()))
        subst f
        simp [wheel, hub, raw, Stateful.evaluate, machine]
        rfl }

theorem spoke_iff (f : Bool → Bool) (n : Nat) :
    (∀ s : Bool, Stateful.evaluate (machine f) (node n 0) (by intro _ h; cases h) s () =
      Stateful.evaluate (machine f) (hub n) (by intro _ h; cases h) s ()) ↔ f = id := by
  constructor
  · intro h
    funext s
    have observed := congrArg (fun p : PMF (Bool × Unit) => p (s, ())) (h s)
    by_contra ne
    change f s ≠ s at ne
    simp [machine, node, hub, raw, Stateful.evaluate] at observed
    change PMF.pure (s, ()) (s, ()) = PMF.pure (f s, ()) (s, ()) at observed
    simp [PMF.pure_apply, Ne.symm ne] at observed
  · rintro rfl s
    simp [machine, node, hub, raw, Stateful.evaluate]
    rfl

end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel
