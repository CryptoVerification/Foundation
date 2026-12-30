module

public import Foundation.Logic.Polygraph.StructuralCartesianLocalHigher

/-!
# A normalization-relative completion of all eighteen typed structural rules

The generators use the library's fixed recursive normalization certificate.
There are eighteen root schemes and four single-argument context schemes,
closed under placement. The schemes have variable-size boundaries.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.StructuralCompletion
open TypedRouting
variable {Atom : Type}
local infixr:70 " ⊙ " => Track.comp

def normalAt {a b : Shape Atom} (t : Layout a b) (p : Wire a b) (eq : normal p = t) :
    ProofTrack p (reify t) :=
  eq ▸ (normalizeCell p).toTrack

theorem stepNormal {a b : Shape Atom} {p q : Wire a b} (s : Step p q) :
    normal p = normal q :=
  s.sound (Slot a) (universal a)

theorem trackNormal {a b : Shape Atom} {p q : Wire a b} (w : ProofTrack p q) :
    normal p = normal q := by
  induction w with
  | refl => rfl
  | step s => exact stepNormal s
  | comp _ _ ih jh => exact ih.trans jh
  | inv _ ih => exact ih.symm

theorem placedTarget {a b c d : Shape Atom} (place : Placement a b c d)
    (t : Layout a b) (p : Wire a b) (eq : normal p = t)
    (u : Layout c d) (outer : normal (place.apply p) = u) :
    normal (place.apply (reify t)) = u :=
  (trackNormal (place.track (normalAt t p eq))).symm.trans outer

/-- No scheme takes a variable path as a parameter. In particular, the
context square refers only to the fixed normalization of its argument. -/
inductive Generator : {a b : Shape Atom} → {p q : Wire a b} → ProofTrack p q →
    ProofTrack p q → Type where
  | root {a b} {p q : Wire a b} (r : Root p q) (t : Layout a b) (eq : normal p = t) :
      Generator (.step (.root r) ⊙ normalAt t q ((stepNormal (.root r)).symm.trans eq))
        (normalAt t p eq)
  | context {a b c d} (place : Placement a b c d) (t : Layout a b) (p : Wire a b)
      (eq : normal p = t) (u : Layout c d) (outer : normal (place.apply p) = u) :
      Generator (place.track (normalAt t p eq) ⊙
        normalAt u (place.apply (reify t)) (placedTarget place t p eq u outer))
        (normalAt u (place.apply p) outer)
  | placed {a b c d} (place : Placement a b c d) {p q : Wire a b} {first second : ProofTrack p q}
      (child : Generator first second) : Generator (place.track first) (place.track second)

def Generator.code : {a b : Shape Atom} → {p q : Wire a b} → {first second : ProofTrack p q} →
    Generator first second → Fin 22
  | _, _, _, _, _, _, .root r _ _ => Fin.castAdd 4 r.code
  | _, _, _, _, _, _, .context (.seqLeft _) _ _ _ _ _ => 18
  | _, _, _, _, _, _, .context (.seqRight _) _ _ _ _ _ => 19
  | _, _, _, _, _, _, .context (.tensorLeft _) _ _ _ _ _ => 20
  | _, _, _, _, _, _, .context (.tensorRight _) _ _ _ _ _ => 21
  | _, _, _, _, _, _, .placed _ g => g.code

abbrev Cell {a b : Shape Atom} {p q : Wire a b} (first second : ProofTrack p q) :=
  Four Generator first second

def whisker {a b c d : Shape Atom} (place : Placement a b c d) : {p q : Wire a b} →
    {first second : ProofTrack p q} → Cell first second →
      Cell (place.track first) (place.track second)
  | _, _, _, _, .refl path => .refl _
  | _, _, _, _, .generator g => .generator (.placed place g)
  | _, _, _, _, .symm child => (whisker place child).symm
  | _, _, _, _, .trans first second => .trans (whisker place first) (whisker place second)
  | _, _, _, _, .comp first second => .comp (whisker place first) (whisker place second)
  | _, _, _, _, .inverse child => .inverse (whisker place child)
  | _, _, _, _, .assoc p q r => .assoc _ _ _
  | _, _, _, _, .leftUnit path => .leftUnit _
  | _, _, _, _, .rightUnit path => .rightUnit _
  | _, _, _, _, .leftInv path => .leftInv _
  | _, _, _, _, .rightInv path => .rightInv _

/-- Two context squares and one recursively generated comparison suffice
to transport a contraction under one additional constructor. -/
def under {a b c d : Shape Atom} (place : Placement a b c d) {p q : Wire a b} (s : Step p q)
    (child : Cell (.step s ⊙ normalAt (normal p) q (stepNormal s).symm)
      (normalAt (normal p) p rfl))
    (u : Layout c d) (eq : normal (place.apply p) = u) :
    Cell (.step (place.step s) ⊙
      normalAt u (place.apply q) ((stepNormal (place.step s)).symm.trans eq))
      (normalAt u (place.apply p) eq) :=
  (Four.comp (.refl (.step (place.step s))) (Four.generator (Generator.context place
    (normal p) q (stepNormal s).symm u ((stepNormal (place.step s)).symm.trans eq))).symm).trans
    ((Four.assoc _ _ _).symm.trans
      ((Four.comp (whisker place child) (.refl _)).trans
        (.generator (.context place (normal p) p rfl u eq))))

def contractStep : {a b : Shape Atom} → {p q : Wire a b} → (s : Step p q) →
    (t : Layout a b) → (eq : normal p = t) →
    Cell (.step s ⊙ normalAt t q ((stepNormal s).symm.trans eq)) (normalAt t p eq)
  | _, _, _, _, .root r, t, eq => .generator (.root r t eq)
  | _, _, _, _, .seqLeft s f, t, eq => under (.seqLeft f) s (contractStep s _ rfl) t eq
  | _, _, _, _, .seqRight f s, t, eq => under (.seqRight f) s (contractStep s _ rfl) t eq
  | _, _, _, _, .tensorLeft s f, t, eq => under (.tensorLeft f) s (contractStep s _ rfl) t eq
  | _, _, _, _, .tensorRight f s, t, eq => under (.tensorRight f) s (contractStep s _ rfl) t eq

def contract {a b : Shape Atom} : {p q : Wire a b} → (w : ProofTrack p q) →
    (t : Layout a b) → (eq : normal p = t) →
    Cell (w ⊙ normalAt t q ((trackNormal w).symm.trans eq)) (normalAt t p eq)
  | _, _, .refl _, _, _ => .leftUnit _
  | _, _, .step s, t, eq => contractStep s t eq
  | _, _, .comp w z, t, eq =>
      (Four.assoc w z _).trans
        ((Four.comp (.refl w) (contract z t ((trackNormal w).symm.trans eq))).trans
          (contract w t eq))
  | _, _, .inv w, t, eq =>
      (Four.comp (.refl (.inv w)) (contract w t ((trackNormal w).trans eq)).symm).trans
        ((Four.assoc _ _ _).symm.trans
          ((Four.comp (.leftInv w) (.refl _)).trans (.leftUnit _)))

def factor {a b : Shape Atom} {p q : Wire a b} (w : ProofTrack p q) :
    Cell w (normalAt (normal p) p rfl ⊙ .inv (normalAt (normal p) q (trackNormal w).symm)) :=
  (Four.rightUnit w).symm.trans
    ((Four.comp (.refl w) (Four.rightInv (normalAt (normal p) q (trackNormal w).symm)).symm).trans
      ((Four.assoc _ _ _).symm.trans (Four.comp (contract w _ rfl) (.refl _))))

def compare {a b : Shape Atom} {p q : Wire a b} (first second : ProofTrack p q) :
    Cell first second :=
  (factor first).trans (factor second).symm

def idempotent {a b : Shape Atom} (t : Layout a b) :
    Cell (normalAt t (reify t) (reify_normal t)) (.refl (reify t)) :=
  compare _ _


/-- Count generator leaves, including repeated occurrences but excluding
the sizes of their variable boundaries and the groupoid operations. -/
def uses {a b : Shape Atom} : {p q : Wire a b} → {first second : ProofTrack p q} →
    Cell first second → Nat
  | _, _, _, _, .generator _ => 1
  | _, _, _, _, .symm child | _, _, _, _, .inverse child => uses child
  | _, _, _, _, .trans first second | _, _, _, _, .comp first second =>
      uses first + uses second
  | _, _, _, _, _ => 0

theorem whisker_uses {a b c d : Shape Atom} (place : Placement a b c d)
    {p q : Wire a b} {first second : ProofTrack p q} (h : Cell first second) :
    uses (whisker place h) = uses h := by
  induction h with
  | trans _ _ ih jh | comp _ _ ih jh => exact congrArg₂ Nat.add ih jh
  | symm _ ih | inverse _ ih => exact ih
  | _ => rfl

def depth : {a b : Shape Atom} → {p q : Wire a b} → Step p q → Nat
  | _, _, _, _, .root _ => 0
  | _, _, _, _, .seqLeft s _ | _, _, _, _, .seqRight _ s
  | _, _, _, _, .tensorLeft s _ | _, _, _, _, .tensorRight _ s => depth s + 1

def depthSum {a b : Shape Atom} : {p q : Wire a b} → ProofTrack p q → Nat
  | _, _, .step s => depth s
  | _, _, .refl _ => 0
  | _, _, .inv w => depthSum w
  | _, _, .comp w z => depthSum w + depthSum z

theorem contractStep_uses {a b : Shape Atom} {p q : Wire a b} (s : Step p q)
    (t : Layout a b) (eq : normal p = t) :
    uses (contractStep s t eq) = 1 + 2 * depth s := by
  induction s with
  | root => rfl
  | seqLeft s f ih | seqRight f s ih | tensorLeft s f ih | tensorRight f s ih =>
      simp only [contractStep, under, uses, depth]
      erw [whisker_uses, ih]
      omega

theorem contract_uses {a b : Shape Atom} {p q : Wire a b} (w : ProofTrack p q)
    (t : Layout a b) (eq : normal p = t) :
    uses (contract w t eq) = stepCount w + 2 * depthSum w := by
  induction w with
  | refl => rfl
  | step s => exact contractStep_uses s t eq
  | comp _ _ one two =>
      simp only [contract, uses, stepCount, depthSum, one, two]
      omega
  | inv _ ih =>
      simp only [contract, uses, stepCount, depthSum, ih]
      omega

theorem compare_uses {a b : Shape Atom} {p q : Wire a b} (first second : ProofTrack p q) :
    uses (compare first second) = stepCount first + stepCount second +
      2 * (depthSum first + depthSum second) := by
  simp only [compare, factor, uses, contract_uses]
  omega


/-- Transporting the target layout cannot change the number of steps. -/
theorem normalAt_count {a b : Shape Atom} (t : Layout a b) (p : Wire a b) (eq : normal p = t) :
    stepCount (normalAt t p eq) = stepCount (normalize p).certificate.toTrack := by
  subst t
  have cast_count : ∀ (x : Layout a b) (h : (normalize p).layout = x),
      stepCount ((h ▸ (normalize p).certificate : Cartesian.Cell p (reify x)).toTrack) =
      stepCount (normalize p).certificate.toTrack := by
    intro x h
    cases h
    rfl
  exact cast_count (normal p) (normalize_layout p)

/-- Expanding the boundary is not constant cost, even without any atomic inputs. -/
def tower : Nat → Wire (Atom := Atom) .unit .unit
  | 0 => .discard .unit
  | n + 1 => .seq (.identity .unit) (tower n)

theorem tower_count (n : Nat) :
    stepCount (normalize (tower (Atom := Atom) n)).certificate.toTrack = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let w := tower (Atom := Atom) n
      change (stepCount (seqLeftTrack w (.step (.root .unitIdentity))) +
        stepCount (seqRightTrack (Wire.discard .unit) (normalize w).certificate.toTrack))
        + 1 = 2 * (n + 1)
      unfold seqLeftTrack seqRightTrack
      rw [stepCount_map, stepCount_map]
      change (1 + stepCount (normalize (tower (Atom := Atom) n)).certificate.toTrack) + 1 = _
      omega

/-- One root family (left identity) already has unbounded boundary length. -/
theorem unbounded (n : Nat) :
    ∃ (p q : Wire (Atom := Atom) .unit .unit) (first second : ProofTrack p q),
      Nonempty (Generator first second) ∧ n < stepCount first := by
  let w := tower (Atom := Atom) n
  let source := Wire.seq (.identity .unit) w
  refine ⟨source, reify (normal source), _, _, ⟨.root (.leftId w) (normal source) rfl⟩, ?_⟩
  rw [stepCount, stepCount, normalAt_count, tower_count]
  omega

end Foundation.Logic.Polygraph.StructuralTransport.Cartesian.Higher.StructuralCompletion
