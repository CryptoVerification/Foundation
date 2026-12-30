module

public import Foundation.Crypto.Logic.Polygraph.ResearchGuardWidth
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find

/-!
# Exact assumption-count / local-width frontiers

An independent product of wheel comparisons. Each component uses a named
guard. Names can be shared. A certificate contains one actual presented
cell per task, with no cross-component generators. We take the union of
the names used and the maximum of the component widths.
-/

@[expose] public section

namespace CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel

/-- Pareto minimality for budgets (number of assumptions, maximum width). -/
def Pareto (R : Nat → Nat → Prop) (b k : Nat) : Prop :=
  R b k ∧ ∀ a j, R a j → a ≤ b → j ≤ k → a = b ∧ j = k

structure Batch (ι G : Type) where
  tasks : Finset ι
  live : tasks.Nonempty
  size : ι → Nat
  guard : ι → G

namespace Batch
variable {ι G : Type} [DecidableEq G] (B : Batch ι G)

abbrev Presentation (ι : Type) := ι → HigherBasis (rules wheel)
abbrev Proof (P : Presentation ι) :=
  ∀ i : ι, PresentedCell (P i) (first (B.size i)) (back (B.size i))

def active (k : Nat) := B.tasks.filter fun i => k < B.size i + 2

/-- Guard of a task whose unconditional comparison exceeds the width cap. -/
def need (k : Nat) := (B.active k).image B.guard

def cost (k : Nat) := (B.need k).card

variable {P : Presentation ι}

def used (c : B.Proof P) : Finset G :=
  (B.tasks.filter fun i => () ∈ PresentedCell.support (c i)).image B.guard

def peak (c : B.Proof P) := B.tasks.sup fun i => width (c i)

theorem need_antitone : Antitone B.need := by
  intro j k h
  apply Finset.image_mono
  exact Finset.monotone_filter_right _ (fun i _ v => lt_of_le_of_lt h v)

theorem cost_antitone : Antitone B.cost :=
  fun _ _ h => Finset.card_le_card (B.need_antitone h)

theorem cost_independent (unique : Set.InjOn B.guard B.tasks) (k : Nat) :
    B.cost k = (B.active k).card :=
  Finset.card_image_of_injOn (unique.mono (Finset.filter_subset _ _))

/-- Necessary even if every component has its own higher presentation. -/
theorem required (c : B.Proof P) {k : Nat} (ok : B.peak c ≤ k) :
    2 ≤ k ∧ B.need k ⊆ B.used c := by
  have lim : ∀ i ∈ B.tasks, width (c i) ≤ k := Finset.sup_le_iff.mp ok
  obtain ⟨i, hi⟩ := B.live
  refine ⟨(lower _ (c i)).1.trans (lim i hi), ?_⟩
  apply Finset.image_mono
  intro j hj
  obtain ⟨mem, big⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨mem, ?_⟩
  by_contra absent
  exact big.not_ge (((lower _ (c j)).2 absent).trans (lim j mem))

/-- The canonical proof is simultaneously optimal for set inclusion and
cardinality at the specified width. -/
def select (k : Nat) : B.Proof (fun _ => basis) :=
  fun i => if B.size i + 2 ≤ k then direct (B.size i) else triangles (B.size i)

theorem selected_used (k : Nat) : B.used (B.select k) = B.need k := by
  unfold used need active
  apply congrArg (Finset.image B.guard)
  apply Finset.filter_congr
  intro i _
  by_cases h : B.size i + 2 ≤ k
  · simp [select, h, (direct_stats _).2, h.not_gt]
  · simp [select, h, triangles_support, Nat.lt_of_not_ge h]

omit [DecidableEq G] in
theorem selected_peak {k : Nat} (h : 2 ≤ k) : B.peak (B.select k) ≤ k := by
  apply Finset.sup_le_iff.mpr
  intro i _
  unfold select
  split
  · rw [(direct_stats _).1]; assumption
  · rw [triangles_width]; exact h

theorem allowed_iff (A : Finset G) (k : Nat) :
    (∃ c : B.Proof (fun _ => basis), B.used c ⊆ A ∧ B.peak c ≤ k) ↔
    2 ≤ k ∧ B.need k ⊆ A := by
  constructor
  · rintro ⟨c, ok, cap⟩
    exact ⟨(B.required c cap).1, (B.required c cap).2.trans ok⟩
  · rintro ⟨floor, ok⟩
    exact ⟨B.select k, by rw [selected_used]; exact ok, B.selected_peak floor⟩

def Fits (b k : Nat) : Prop :=
  ∃ c : B.Proof (fun _ => basis), (B.used c).card ≤ b ∧ B.peak c ≤ k

theorem fits_iff (b k : Nat) : B.Fits b k ↔ 2 ≤ k ∧ B.cost k ≤ b := by
  constructor
  · rintro ⟨c, ok, cap⟩
    obtain ⟨floor, sub⟩ := B.required c cap
    exact ⟨floor, (Finset.card_le_card sub).trans ok⟩
  · rintro ⟨floor, ok⟩
    exact ⟨B.select k, by rw [selected_used]; exact ok, B.selected_peak floor⟩

theorem pareto_iff (b k : Nat) :
    Pareto B.Fits b k ↔ 2 ≤ k ∧ b = B.cost k ∧ (k = 2 ∨ B.cost k < B.cost (k-1)) := by
  constructor
  · rintro ⟨feas, minimal⟩
    obtain ⟨floor, le⟩ := (B.fits_iff _ _).mp feas
    have eq := (minimal _ _ ((B.fits_iff (B.cost k) k).mpr ⟨floor, le_rfl⟩) le le_rfl).1
    refine ⟨floor, eq.symm, or_iff_not_imp_left.mpr ?_⟩
    intro ne
    by_contra! prev
    have e := (minimal b (k-1) ((B.fits_iff _ _).mpr ⟨by omega, by omega⟩)
      le_rfl (by omega)).2
    omega
  · rintro ⟨floor, rfl, drop⟩
    refine ⟨(B.fits_iff _ _).mpr ⟨floor, le_rfl⟩, ?_⟩
    intro a j fits le cap
    obtain ⟨lo, bound⟩ := (B.fits_iff _ _).mp fits
    refine ⟨le.antisymm ((B.cost_antitone cap).trans bound), ?_⟩
    by_contra ne
    have aux := B.cost_antitone (show j ≤ k - 1 by omega)
    omega

/-- A Pareto budget is attained with equality in both coordinates. -/
theorem attained {b k : Nat} (h : Pareto B.Fits b k) :
    (B.used (B.select k)).card = b ∧ B.peak (B.select k) = k := by
  obtain ⟨floor, eq, _⟩ := (B.pareto_iff _ _).mp h
  apply h.2 _ _ ⟨B.select k, le_rfl, le_rfl⟩ _ (B.selected_peak floor)
  rw [selected_used, eq]
  exact le_rfl

/-- Only actual unconditional widths and the floor can be breakpoints. -/
def candidates := insert 2 (B.tasks.image fun i => B.size i + 2)

theorem breakpoint {k : Nat} (h : B.cost k < B.cost (k-1)) : k ∈ B.candidates := by
  by_contra miss
  have sub : B.need (k-1) ⊆ B.need k := by
    apply Finset.image_mono
    intro i hi
    obtain ⟨mem, big⟩ := Finset.mem_filter.mp hi
    have ne : B.size i + 2 ≠ k :=
      fun e => miss (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, mem, e⟩))
    exact Finset.mem_filter.mpr ⟨mem, by omega⟩
  exact h.not_ge (Finset.card_le_card sub)

def frontier : Finset (Nat × Nat) :=
  (B.candidates.filter fun k => 2 ≤ k ∧ (k = 2 ∨ B.cost k < B.cost (k-1))).image
    fun k => (B.cost k, k)

theorem mem_frontier (b k : Nat) : (b,k) ∈ B.frontier ↔ Pareto B.Fits b k := by
  rw [pareto_iff, frontier, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, e⟩
    obtain ⟨_, lo, drop⟩ := Finset.mem_filter.mp hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨lo, rfl, drop⟩
  · rintro ⟨lo, rfl, drop⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨?_, lo, drop⟩, rfl⟩
    rcases drop with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact B.breakpoint h


/-- One effective threshold per distinct name, even for shared guards. -/
def threshold (g : G) :=
  (B.tasks.filter fun i => B.guard i = g).sup fun i => B.size i + 2

theorem mem_need (g : G) (k : Nat) :
    g ∈ B.need k ↔ k < B.threshold g := by
  rw [need, active, Finset.mem_image, threshold, Finset.lt_sup_iff]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨mem, big⟩, name⟩
    exact ⟨i, ⟨mem, name⟩, big⟩
  · rintro ⟨i, ⟨mem, name⟩, big⟩
    exact ⟨i, ⟨mem, big⟩, name⟩

theorem drop_iff {k : Nat} (pos : 0 < k) :
    B.cost k < B.cost (k-1) ↔ ∃ g, B.threshold g = k := by
  have sub := B.need_antitone (Nat.sub_le k 1)
  constructor
  · intro drop
    by_contra missing
    apply drop.not_ge
    apply Finset.card_le_card
    intro g mem
    rw [mem_need] at mem ⊢
    have ne : B.threshold g ≠ k := fun e => missing ⟨g,e⟩
    omega
  · rintro ⟨g, e⟩
    apply Finset.card_lt_card
    refine ⟨sub, fun h => ?_⟩
    have mem : g ∈ B.need (k-1) := (B.mem_need _ _).mpr (by omega)
    have h' := (B.mem_need _ _).mp (h mem)
    omega

theorem exact_frontier (b k : Nat) :
    Pareto B.Fits b k ↔ 2 ≤ k ∧ b = B.cost k ∧ (k = 2 ∨ ∃ g, B.threshold g = k) := by
  rw [pareto_iff]
  by_cases h : 2 ≤ k
  · rw [drop_iff B (show 0 < k by omega)]
  · simp [h]

/-- All truth assignments to the names are possible in the stateful
wheel models. The component at i uses model (action A (B.guard i)). -/
def action (A : Finset G) (g : G) : Bool → Bool :=
  if g ∈ A then id else Bool.not

theorem independent_truth (A : Finset G) (g : G) (n : Nat) :
    (∀ s : Bool, Stateful.evaluate (machine (action A g)) (node n 0)
      (by intro _ h; cases h) s () =
      Stateful.evaluate (machine (action A g)) (hub n) (by intro _ h; cases h) s ()) ↔ g ∈ A := by
  rw [spoke_iff]
  have ne : Bool.not ≠ id := fun e => by have h := congrFun e true; contradiction
  by_cases h : g ∈ A <;> simp [action, h, ne]


/-- f t is the desired minimum number of assumptions at width t+2.
A task at level i is active until the last t with i < f t. -/
def realize (f : Nat → Nat) (N : Nat) : Batch Nat Nat where
  tasks := Finset.range (max 1 (f 0))
  live := ⟨0, Finset.mem_range.mpr (by omega)⟩
  size i := (Finset.range N).sup fun t => if i < f t then t+1 else 0
  guard := id

theorem realize_active (f : Nat → Nat) (N : Nat) (mono : Antitone f) (stop : f N = 0)
    (i t : Nat) : t < (realize f N).size i ↔ i < f t := by
  simp only [realize, Finset.lt_sup_iff, Finset.mem_range]
  constructor
  · rintro ⟨j, _, h⟩
    split at h
    · exact lt_of_lt_of_le (by assumption) (mono (show t ≤ j by omega))
    · omega
  · intro h
    have lt : t < N := by
      by_contra! ge
      have := mono ge
      omega
    exact ⟨t, lt, by simp [h]⟩

theorem realize_need (f : Nat → Nat) (N : Nat) (mono : Antitone f) (stop : f N = 0)
    (t : Nat) : (realize f N).need (t+2) = Finset.range (f t) := by
  ext i
  rw [need, active, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, mem, eq⟩
    change j = i at eq
    subst j
    exact (realize_active f N mono stop i t).mp (Nat.lt_of_add_lt_add_right
      (Finset.mem_filter.mp mem).2)
  · intro h
    refine ⟨i, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_range.mpr (lt_of_lt_of_le h
        ((mono (Nat.zero_le t)).trans (le_max_right _ _)))
    · exact Nat.add_lt_add_right ((realize_active f N mono stop i t).mpr h) 2

theorem realize_cost (f : Nat → Nat) (N : Nat) (mono : Antitone f) (stop : f N = 0)
    (t : Nat) : (realize f N).cost (t+2) = f t := by
  rw [cost, realize_need f N mono stop, Finset.card_range]

/-- The four necessary conditions on a budget relation, with a width
floor of two, a feasible point on that floor and a guard-free proof. -/
structure Normalized (R : Nat → Nat → Prop) : Prop where
  up : ∀ {a j b k}, R a j → a ≤ b → j ≤ k → R b k
  floor : ∀ {b k}, R b k → 2 ≤ k
  base : ∃ b, R b 2
  free : ∃ k, R 0 k

theorem normalized : Normalized B.Fits where
  up := by
    rintro a j b k ⟨c, size, w⟩ h le
    exact ⟨c, size.trans h, w.trans le⟩
  floor := fun h => ((B.fits_iff _ _).mp h).1
  base := ⟨B.cost 2, (B.fits_iff _ _).mpr ⟨le_rfl, le_rfl⟩⟩
  free := by
    let D := B.tasks.sup B.size
    refine ⟨D+2, (B.fits_iff _ _).mpr ⟨by omega, ?_⟩⟩
    have e : B.active (D+2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨mem, big⟩ := Finset.mem_filter.mp hi
      have h : B.size i ≤ D := Finset.le_sup (f := B.size) mem
      omega
    simp [cost, need, e]

/-- Every normalized budget relation can be represented with independent
guards. Extracting minima from an arbitrary relation uses classical logic.
The construction from an explicit staircase above is computable. -/
theorem representation (R : Nat → Nat → Prop) :
    Normalized R ↔ ∃ C : Batch Nat Nat, Function.Injective C.guard ∧
      ∀ b k, C.Fits b k ↔ R b k := by
  classical
  constructor
  · intro h
    obtain ⟨a, base⟩ := h.base
    obtain ⟨N, free⟩ := h.free
    have existsCost (t : Nat) : ∃ b, R b (t+2) :=
      ⟨a, h.up base le_rfl (by omega)⟩
    let f := fun t => Nat.find (existsCost t)
    have spec (t : Nat) : R (f t) (t+2) := Nat.find_spec (existsCost t)
    have minCost (t b : Nat) (ok : R b (t+2)) : f t ≤ b :=
      Nat.find_min' (existsCost t) ok
    have mono : Antitone f := by
      intro s t le
      exact minCost t (f s) (h.up (spec s) le_rfl (by omega))
    have stop : f N = 0 := Nat.eq_zero_of_le_zero
      (minCost N 0 (h.up free le_rfl (by omega)))
    refine ⟨realize f N, fun _ _ e => e, ?_⟩
    intro b k
    rw [fits_iff]
    by_cases lo : 2 ≤ k
    · obtain ⟨t, rfl⟩ : ∃ t, k = t+2 := ⟨k-2, by omega⟩
      rw [realize_cost f N mono stop]
      exact ⟨fun ok => h.up (spec t) ok.2 le_rfl, fun ok => ⟨lo, minCost t b ok⟩⟩
    · exact iff_of_false (fun p => lo p.1) (fun p => lo (h.floor p))
  · rintro ⟨C, _, eq⟩
    have e : C.Fits = R := funext fun b => funext fun k => propext (eq b k)
    exact e ▸ C.normalized


/-- Keep the identity of the available assumptions, not just their count. -/
def Allows (A : Finset G) (k : Nat) : Prop :=
  ∃ c : B.Proof (fun _ => basis), B.used c ⊆ A ∧ B.peak c ≤ k

theorem fits_by_names (b k : Nat) :
    B.Fits b k ↔ ∃ A : Finset G, A.card ≤ b ∧ B.Allows A k := by
  constructor
  · rintro ⟨c, size, cap⟩
    exact ⟨_, size, c, Finset.Subset.refl _, cap⟩
  · rintro ⟨_, size, c, sub, cap⟩
    exact ⟨c, (Finset.card_le_card sub).trans size, cap⟩

/-- At fixed width the allowed sets form a filter. A finite seed suffices,
even if the ambient type of possible names is infinite. -/
structure Named (R : Finset G → Nat → Prop) : Prop where
  up : ∀ {A D j k}, R A j → A ⊆ D → j ≤ k → R D k
  floor : ∀ {A k}, R A k → 2 ≤ k
  base : ∃ U, U.Nonempty ∧ R U 2
  free : ∃ k, R ∅ k
  meet : ∀ {A D k}, R A k → R D k → R (A ∩ D) k

theorem named : Named B.Allows where
  up := by
    rintro A D j k ⟨c, sub, cap⟩ h le
    exact ⟨c, sub.trans h, cap.trans le⟩
  floor := by
    intro A k ok
    exact ((B.allowed_iff A k).mp ok).1
  base := by
    refine ⟨B.tasks.image B.guard, B.live.image _, (B.allowed_iff _ _).mpr ⟨le_rfl, ?_⟩⟩
    exact Finset.image_mono _ (Finset.filter_subset _ _)
  free := by
    obtain ⟨k, h⟩ := B.normalized.free
    obtain ⟨A, size, ok⟩ := (B.fits_by_names _ _).mp h
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)] at ok
    exact ⟨k, ok⟩
  meet := by
    intro A D k left right
    obtain ⟨floor, l⟩ := (B.allowed_iff _ _).mp left
    have r := ((B.allowed_iff _ _).mp right).2
    exact (B.allowed_iff _ _).mpr ⟨floor, Finset.subset_inter l r⟩

variable {R : Finset G → Nat → Prop}

/-- The intersection property turns individual omission tests into a
simultaneous omission test. -/
theorem Named.omit_iff (h : Named R) {U : Finset G} (seed : R U 2)
    (A : Finset G) {k : Nat} (floor : 2 ≤ k) :
    R A k ↔ ∀ g ∈ U, g ∉ A → R (U.erase g) k := by
  have base := h.up seed (Finset.Subset.refl _) floor
  constructor
  · intro ok g _ absent
    apply h.up (h.meet base ok) _ le_rfl
    intro j hj
    obtain ⟨mem, yes⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_erase.mpr ⟨fun e => absent (e ▸ yes), mem⟩
  · intro tests
    have remove (S : Finset G) (sub : S ⊆ U \ A) : R (U \ S) k := by
      induction S using Finset.induction_on with
      | empty => simpa using base
      | @insert g S _ ih =>
        obtain ⟨mem, absent⟩ := Finset.mem_sdiff.mp (sub (Finset.mem_insert_self g _))
        have prev := ih ((Finset.subset_insert g S).trans sub)
        apply h.up (h.meet prev (tests g mem absent)) _ le_rfl
        intro j hj
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase] at hj
        exact Finset.mem_sdiff.mpr ⟨hj.1.1, fun e =>
          (Finset.mem_insert.mp e).elim hj.2.1 hj.1.2⟩
    apply h.up (remove _ (Finset.Subset.refl _)) _ le_rfl
    intro g hg
    obtain ⟨mem, no⟩ := Finset.mem_sdiff.mp hg
    by_contra absent
    exact no (Finset.mem_sdiff.mpr ⟨mem, absent⟩)

/-- Characterization preserving every named allowance, not only the
Pareto cardinalities. Each required name gets its own wheel. -/
theorem named_representation (S : Finset G → Nat → Prop) :
    Named S ↔ ∃ C : Batch G G, C.guard = id ∧ ∀ A k, C.Allows A k ↔ S A k := by
  classical
  constructor
  · intro h
    obtain ⟨U, live, seed⟩ := h.base
    obtain ⟨N, free⟩ := h.free
    have ex (g : G) : ∃ t : Nat, S (U.erase g) (t+2) :=
      ⟨N, h.up free (Finset.empty_subset _) (by omega)⟩
    let d := fun g => Nat.find (ex g)
    have cutoff (g : G) (t : Nat) : d g ≤ t ↔ S (U.erase g) (t+2) :=
      ⟨fun le => h.up (Nat.find_spec (ex g)) (Finset.Subset.refl _)
        (Nat.add_le_add_right le 2), Nat.find_min' (ex g)⟩
    let C : Batch G G := ⟨U, live, d, id⟩
    refine ⟨C, rfl, ?_⟩
    intro A k
    change (∃ c : C.Proof (fun _ => basis), C.used c ⊆ A ∧ C.peak c ≤ k) ↔ _
    rw [allowed_iff]
    by_cases lo : 2 ≤ k
    · obtain ⟨t, rfl⟩ : ∃ t, k = t+2 := ⟨k-2, by omega⟩
      rw [h.omit_iff seed A lo]
      constructor
      · rintro ⟨_, sub⟩ g mem absent
        apply (cutoff g t).mp
        by_contra! big
        exact absent (sub (Finset.mem_image.mpr ⟨g,
          Finset.mem_filter.mpr ⟨mem, Nat.add_lt_add_right big 2⟩, rfl⟩))
      · intro tests
        refine ⟨lo, ?_⟩
        intro g hg
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨mem, big⟩ := Finset.mem_filter.mp hj
        change t+2 < d j + 2 at big
        by_contra absent
        have le := (cutoff j t).mpr (tests j mem absent)
        omega
    · exact iff_of_false (fun p => lo p.1) (fun p => lo (h.floor p))
  · rintro ⟨C, _, eq⟩
    have e : C.Allows = S := funext fun A => funext fun k => propext (eq A k)
    exact e ▸ C.named


/-- For a fixed guard budget it suffices to search the finite candidate
set, even when the input widths have large gaps. -/
def affordable (b : Nat) :=
  B.candidates.filter fun k => 2 ≤ k ∧ B.cost k ≤ b

theorem candidate_below {b k : Nat} (ok : B.Fits b k) :
    ∃ j ∈ B.affordable b, j ≤ k := by
  induction k with
  | zero => have h := B.normalized.floor ok; omega
  | succ k ih =>
    have p := (B.fits_iff _ _).mp ok
    by_cases prev : B.Fits b k
    · obtain ⟨j, mem, le⟩ := ih prev
      exact ⟨j, mem, by omega⟩
    refine ⟨k+1, Finset.mem_filter.mpr ⟨?_, p⟩, le_rfl⟩
    by_cases low : k+1 = 2
    · rw [low]; exact Finset.mem_insert_self _ _
    apply B.breakpoint
    have over : b < B.cost k := lt_of_not_ge fun h =>
      prev ((B.fits_iff b k).mpr ⟨by omega, h⟩)
    exact p.2.trans_lt over

theorem affordable_nonempty (b : Nat) : (B.affordable b).Nonempty := by
  obtain ⟨k, ok⟩ := B.normalized.free
  obtain ⟨j, mem, _⟩ := B.candidate_below (B.normalized.up ok (Nat.zero_le b) le_rfl)
  exact ⟨j, mem⟩

def bestWidth (b : Nat) := (B.affordable b).min' (B.affordable_nonempty b)

theorem bestWidth_iff (b k : Nat) : B.bestWidth b ≤ k ↔ B.Fits b k := by
  constructor
  · intro bound
    have mem : B.bestWidth b ∈ B.affordable b := Finset.min'_mem _ _
    exact B.normalized.up ((B.fits_iff _ _).mpr (Finset.mem_filter.mp mem).2) le_rfl bound
  · intro ok
    obtain ⟨j, mem, le⟩ := B.candidate_below ok
    exact (Finset.min'_le _ j mem).trans le

def optimize (b : Nat) := B.select (B.bestWidth b)

theorem best_pareto (b : Nat) :
    Pareto B.Fits (B.cost (B.bestWidth b)) (B.bestWidth b) := by
  have ok := (B.bestWidth_iff b _).mp le_rfl
  obtain ⟨floor, size⟩ := (B.fits_iff _ _).mp ok
  refine ⟨(B.fits_iff _ _).mpr ⟨floor, le_rfl⟩, ?_⟩
  intro a j fits le cap
  have eq := cap.antisymm ((B.bestWidth_iff b j).mpr
    (B.normalized.up fits (le.trans size) le_rfl))
  subst j
  exact ⟨le.antisymm ((B.fits_iff _ _).mp fits).2, rfl⟩

/-- Returns real component cells. No other presentations on the same
component steps can achieve a smaller maximum width under this budget. -/
theorem optimal (b : Nat) :
    (B.used (B.optimize b)).card ≤ b ∧ B.peak (B.optimize b) = B.bestWidth b ∧
    ∀ (Q : Presentation ι) (c : B.Proof Q), (B.used c).card ≤ b →
      B.bestWidth b ≤ B.peak c := by
  have a := B.attained (B.best_pareto b)
  have ok := (B.fits_iff _ _).mp ((B.bestWidth_iff b _).mp le_rfl)
  refine ⟨a.1.le.trans ok.2, a.2, ?_⟩
  intro Q c size
  obtain ⟨floor, sub⟩ := B.required c le_rfl
  exact (B.bestWidth_iff _ _).mpr ((B.fits_iff _ _).mpr
    ⟨floor, (Finset.card_le_card sub).trans size⟩)

end Batch
end CryptoLogic.Polygraph.MixedCircuit.Stateful.WiringUnion.Cycles.Wheel
