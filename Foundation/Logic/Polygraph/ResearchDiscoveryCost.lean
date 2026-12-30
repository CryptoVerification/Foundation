module

public import Foundation.Logic.Polygraph.ResearchDiscovery

/-!
# Joint choice of a decomposition and a route

Each global step is replayed through the selected components at its own
budget. Charge the declared guard union, maximum width, number of replay
steps and the sum of supplied nonnegative per-step times. Erasing loops
cannot worsen any of these quantities.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph.Interaction.Discovery

variable {G X : Type} {n : Nat} {W : System G X}

structure Hop (W : System G X) where
  arc : Arc W
  rev : Bool

namespace Hop

def src (h : Hop W) := if h.rev then h.arc.dst else h.arc.src
def dst (h : Hop W) := if h.rev then h.arc.src else h.arc.dst
def guards (h : Hop W) := W.needs h.arc.edge
def width (h : Hop W) := W.width h.arc.edge

def step (h : Hop W) : W.Run h.guards h.width h.src h.dst := by
  rcases h with ⟨a, b⟩
  cases b
  · exact System.single a.edge
  · exact (System.single a.edge).inv

end Hop

abbrev Word (W : System G X) := List (Hop W)

def Chain (x y : X) : Word W → Prop
  | [] => x = y
  | a :: p => a.src = x ∧ Chain a.dst y p

instance [DecidableEq X] (x y : X) (p : Word W) : Decidable (Chain x y p) := by
  induction p generalizing x with
  | nil => exact inferInstanceAs (Decidable (x = y))
  | cons a p ih =>
    rw [Chain]
    letI := ih a.dst
    infer_instance

def alphabet (E : Inventory W) : List (Hop W) :=
  E.arcs.flatMap fun a => [⟨a,false⟩, ⟨a,true⟩]

theorem mem_alphabet (E : Inventory W) (a : Hop W) : a ∈ alphabet E := by
  rcases a with ⟨⟨s,t,e⟩, b⟩
  refine List.mem_flatMap.mpr ⟨_, E.covers e, ?_⟩
  cases b <;> simp

variable [DecidableEq X]

/-- Enumerate paths without revisiting a vertex. -/
def pathsTo (E : Inventory W) (y : X) : Nat → Finset X → X → List (Word W)
  | 0, _, _ => []
  | fuel+1, seen, x =>
    if x ∈ seen then [] else if x = y then [[]] else
      (alphabet E).flatMap fun a => if a.src = x then
        (pathsTo E y fuel (insert x seen) a.dst).map (a :: ·) else []

theorem pathsTo_sound (E : Inventory W) (y : X) (fuel : Nat)
    (seen : Finset X) (x : X) (p : Word W) (h : p ∈ pathsTo E y fuel seen x) :
    Chain x y p := by
  induction fuel generalizing x p seen with
  | zero => cases h
  | succ f ih =>
    rw [pathsTo] at h
    split at h
    · cases h
    split at h
    · rename_i e
      cases List.mem_singleton.mp h
      exact e
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
    split at ha
    · rename_i e
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ⟨e, ih _ _ _ hq⟩
    · cases ha

/-- Start at the last occurrence of x in the given route. -/
theorem lastStart (p : Word W) (z x y : X) (ok : Chain z y p)
    (hit : ∃ a ∈ p, a.src = x) :
    ∃ a q, (a :: q) <:+ p ∧ a.src = x ∧ Chain a.dst y q ∧ ∀ b ∈ q, b.src ≠ x := by
  induction p generalizing z with
  | nil => simp at hit
  | cons a p ih =>
    rw [Chain] at ok
    by_cases again : ∃ b ∈ p, b.src = x
    · obtain ⟨b, q, tail, e, good, avoids⟩ := ih _ ok.2 again
      obtain ⟨u, rfl⟩ := tail
      exact ⟨b, q, ⟨a :: u, rfl⟩, e, good, avoids⟩
    · obtain ⟨b, mem, eq⟩ := hit
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨_, p, List.suffix_refl _, eq, ok.2, fun b mem e => again ⟨b,mem,e⟩⟩
      · exact False.elim (again ⟨b,rest,eq⟩)

/-- Every route has a loop-erased sublist in the finite enumeration. -/
theorem erase_loops [Fintype X] (E : Inventory W) (y : X) (fuel : Nat)
    (seen : Finset X) (x : X) (p : Word W)
    (enough : Fintype.card X ≤ seen.card + fuel)
    (ok : Chain x y p) (last : y ∉ seen) (fresh : ∀ a ∈ p, a.src ∉ seen) :
    ∃ q ∈ pathsTo E y fuel seen x, q.Sublist p := by
  induction fuel generalizing seen x p with
  | zero =>
    have le := Finset.card_le_univ (insert y seen)
    rw [Finset.card_insert_of_notMem last] at le
    omega
  | succ f ih =>
    have safe : x ∉ seen := by
      cases p with
      | nil => rw [Chain] at ok; exact ok.symm ▸ last
      | cons a p => rw [Chain] at ok; exact ok.1 ▸ fresh a List.mem_cons_self
    rw [pathsTo, if_neg safe]
    split
    · exact ⟨[], List.mem_singleton_self _, List.nil_sublist _⟩
    rename_i ne
    have hit : ∃ a ∈ p, a.src = x := by
      cases p with
      | nil => exact False.elim (ne ok)
      | cons a p => exact ⟨a,List.mem_cons_self,ok.1⟩
    obtain ⟨a, t, sub, eq, good, avoids⟩ := lastStart p x x y ok hit
    have bound : Fintype.card X ≤ (insert x seen).card + f := by
      rw [Finset.card_insert_of_notMem safe]; omega
    have tail : y ∉ insert x seen := by simp [Ne.symm ne, last]
    have clean : ∀ b ∈ t, b.src ∉ insert x seen := by
      intro b mem
      have h := fresh b (sub.subset (List.mem_cons_of_mem _ mem))
      simp [avoids b mem, h]
    obtain ⟨q, mem, small⟩ := ih _ _ _ bound good tail clean
    refine ⟨a :: q, List.mem_flatMap.mpr ⟨a, mem_alphabet E a, ?_⟩,
      (small.cons_cons _).trans sub.sublist⟩
    rw [if_pos eq]
    exact List.mem_map.mpr ⟨q, mem, rfl⟩



def charge (fee : Arc W → Nat) {A : Finset G} {k : Nat} :
    {x y : X} → W.Run A k x y → Nat
  | _, _, .refl _ => 0
  | u, v, .step e => fee ⟨u,v,e.val⟩
  | _, _, .comp p q => charge fee p + charge fee q
  | _, _, .inv p => charge fee p

omit [DecidableEq X] in
theorem charge_widen (fee : Arc W → Nat) {A D : Finset G} {k l : Nat} {x y : X}
    (sub : A ⊆ D) (le : k ≤ l) (p : W.Run A k x y) :
    charge fee (System.widen sub le p) = charge fee p := by
  induction p <;> simp_all only [System.widen, Track.map, charge, id_eq]

def peak : Word W → Nat
  | [] => 0
  | a :: p => max a.width (peak p)

variable [DecidableEq G]

def support : Word W → Finset G
  | [] => ∅
  | a :: p => a.guards ∪ support p

def usage (f : Hop W → Nat) : Word W → Nat
  | [] => 0
  | a :: p => f a + usage f p

omit [DecidableEq X] in
theorem sublist_cost {p q : Word W} (h : p.Sublist q) :
    support p ⊆ support q ∧ peak p ≤ peak q ∧ ∀ f, usage f p ≤ usage f q := by
  induction h with
  | slnil => exact ⟨Finset.Subset.refl _, le_rfl, fun _ => le_rfl⟩
  | cons a _ ih =>
    exact ⟨ih.1.trans Finset.subset_union_right, ih.2.1.trans (le_max_right _ _),
      fun f => (ih.2.2 f).trans (Nat.le_add_left _ _)⟩
  | cons_cons a _ ih =>
    exact ⟨Finset.union_subset_union (Finset.Subset.refl _) ih.1, max_le_max le_rfl ih.2.1,
      fun f => Nat.add_le_add_left (ih.2.2 f) _⟩

variable {S : System G (Fin n)} {E : Inventory S} {x y : Fin n}

abbrev Split (E : Inventory S) := {p // p ∈ E.discover}

def replay (D : Split E) (a : Hop S) : S.Run a.guards a.width a.src a.dst :=
  (E.certify D.val D.property).serial a.step

/-- Actual replay through the discovered local components. -/
def emit (D : Split E) {y : Fin n} : {x : Fin n} → (p : Word S) → Chain x y p →
    S.Run (support p) (peak p) x y
  | _, [], h => Track.ofEq h
  | _, a :: p, h => by
    rw [Chain] at h
    cases h.1
    exact .comp (System.widen Finset.subset_union_left (le_max_left _ _) (replay D a))
      (System.widen Finset.subset_union_right (le_max_right _ _) (emit D p h.2))

theorem emit_charge (fee : Arc S → Nat) (D : Split E) (p : Word S) (ok : Chain x y p) :
    charge fee (emit D p ok) = usage (fun a => charge fee (replay D a)) p := by
  induction p generalizing x with
  | nil => change x = y at ok; subst x; rfl
  | cons a p ih =>
    rw [Chain] at ok
    cases ok.1
    rw [emit]
    change charge fee (System.widen _ _ (replay D a)) +
      charge fee (System.widen _ _ (emit D p ok.2)) = _
    erw [charge_widen, charge_widen, ih]
    rfl

structure Plan (E : Inventory S) (x y : Fin n) where
  layout : Split E
  path : Word S
  valid : Chain x y path

def Plan.run (p : Plan E x y) := emit p.layout p.path p.valid

abbrev Score := Nat × Nat × Nat × Nat

def Plan.score (fee : Arc S → Nat) (p : Plan E x y) : Score :=
  ((support p.path).card, peak p.path, charge (fun _ => 1) p.run, charge fee p.run)

theorem Plan.mono (fee : Arc S → Nat) (p q : Plan E x y)
    (same : p.layout = q.layout) (sub : p.path.Sublist q.path) : p.score fee ≤ q.score fee := by
  obtain ⟨s, w, h⟩ := sublist_cost sub
  unfold score run
  rw [emit_charge, emit_charge, emit_charge, emit_charge, same]
  exact ⟨Finset.card_le_card s, w, h _, h _⟩

def plans (E : Inventory S) (x y : Fin n) : List (Plan E x y) :=
  E.discover.attach.flatMap fun D =>
    (pathsTo E y n ∅ x).attach.map fun p => ⟨D, p.val, pathsTo_sound _ _ _ _ _ _ p.property⟩

theorem covers (fee : Arc S → Nat) (p : Plan E x y) :
    ∃ q ∈ plans E x y, q.score fee ≤ p.score fee := by
  obtain ⟨q, mem, sub⟩ := erase_loops E y n ∅ x p.path (by simp) p.valid (by simp) (by simp)
  let out : Plan E x y := ⟨p.layout,q,pathsTo_sound _ _ _ _ _ _ mem⟩
  refine ⟨out, List.mem_flatMap.mpr ⟨p.layout, List.mem_attach _ _, ?_⟩, out.mono fee p rfl sub⟩
  exact List.mem_map.mpr ⟨⟨q,mem⟩,List.mem_attach _ _,rfl⟩

def dominates (a b : Score) : Bool :=
  decide (a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2.1 ≤ b.2.2.1 ∧ a.2.2.2 ≤ b.2.2.2 ∧ a ≠ b)

theorem dominates_iff (a b : Score) : dominates a b = true ↔ a < b := by
  rw [dominates, decide_eq_true_iff, lt_iff_le_and_ne]
  exact ⟨fun ⟨h,i,j,k,e⟩ => ⟨⟨h,i,j,k⟩,e⟩,
    fun ⟨⟨h,i,j,k⟩,e⟩ => ⟨h,i,j,k,e⟩⟩

def optimize (E : Inventory S) (x y : Fin n) (fee : Arc S → Nat) : List (Plan E x y) :=
  let ps := plans E x y
  let scores := ps.map (Plan.score fee)
  ps.filter fun p =>
    let target := p.score fee
    !(scores.any fun s => dominates s target)

theorem optimize_iff (fee : Arc S → Nat) (p : Plan E x y) :
    p ∈ optimize E x y fee ↔ p ∈ plans E x y ∧
      ∀ q : Plan E x y, ¬ q.score fee < p.score fee := by
  simp only [optimize, List.mem_filter, Bool.not_eq_true', List.any_map, List.any_eq_false]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h q better
    obtain ⟨u, mem, le⟩ := covers fee q
    have yes := (dominates_iff _ _).mpr (lt_of_le_of_lt le better)
    exact h u mem yes
  · intro h q _
    exact fun good => h q ((dominates_iff _ _).mp good)

theorem all_optimal_scores (fee : Arc S → Nat) (p : Plan E x y)
    (minimal : ∀ q : Plan E x y, ¬ q.score fee < p.score fee) :
    ∃ q ∈ optimize E x y fee, q.score fee = p.score fee := by
  obtain ⟨q, mem, le⟩ := covers fee p
  have eq : q.score fee = p.score fee := le.eq_of_not_lt (minimal q)
  exact ⟨q, (optimize_iff _ _).mpr ⟨mem, by rw [eq]; exact minimal⟩, eq⟩


/-- Sum is used only as a well-founded rank, never to select the frontier. -/
def rank (s : Score) := s.1 + s.2.1 + s.2.2.1 + s.2.2.2

theorem rank_lt {a b : Score} (lt : a < b) : rank a < rank b := by
  rcases a with ⟨a,b1,c,d⟩
  rcases b with ⟨e,f,g,h⟩
  obtain ⟨⟨l,m,n,o⟩,ne⟩ := lt_iff_le_and_ne.mp lt
  simp only [rank, ne_eq, Prod.mk.injEq] at *
  omega

theorem dominates_all (fee : Arc S → Nat) (p : Plan E x y) :
    ∃ q ∈ optimize E x y fee, q.score fee ≤ p.score fee := by
  by_cases h : ∃ u : Plan E x y, u.score fee < p.score fee
  · obtain ⟨u, lt⟩ := h
    obtain ⟨q, mem, better⟩ := dominates_all fee u
    exact ⟨q, mem, better.trans lt.le⟩
  · obtain ⟨q,mem,eq⟩ := all_optimal_scores fee p (fun u lt => h ⟨u,lt⟩)
    exact ⟨q,mem,eq.le⟩
termination_by rank (p.score fee)
decreasing_by exact rank_lt lt

def Within (S : System G (Fin n)) (A : Finset G) (k : Nat) (x y : Fin n) :=
  ∃ p : Word S, Chain x y p ∧ support p ⊆ A ∧ peak p ≤ k

theorem Within.trans {A : Finset G} {k : Nat} {z : Fin n}
    (left : Within S A k x y) (right : Within S A k y z) : Within S A k x z := by
  obtain ⟨p, valid, sub, le⟩ := left
  induction p generalizing x with
  | nil => rw [Chain] at valid; exact valid.symm ▸ right
  | cons a p ih =>
    rw [Chain] at valid
    rw [support, Finset.union_subset_iff] at sub
    rw [peak, max_le_iff] at le
    obtain ⟨q, ok, sg, cap⟩ := ih valid.2 sub.2 le.2
    exact ⟨a :: q, ⟨valid.1, ok⟩, Finset.union_subset sub.1 sg, max_le le.1 cap⟩

theorem both_ways {A : Finset G} {k : Nat} (p : S.Run A k x y) :
    Within S A k x y ∧ Within S A k y x := by
  induction p with
  | refl => constructor <;> exact ⟨[], rfl, Finset.empty_subset _, Nat.zero_le _⟩
  | @step u v e =>
    let a : Arc S := ⟨u,v,e.val⟩
    exact ⟨⟨[⟨a,false⟩], ⟨rfl,rfl⟩, Finset.union_subset e.property.1 (Finset.empty_subset _),
        max_le e.property.2 (Nat.zero_le _)⟩,
      ⟨[⟨a,true⟩], ⟨rfl,rfl⟩, Finset.union_subset e.property.1 (Finset.empty_subset _),
        max_le e.property.2 (Nat.zero_le _)⟩⟩
  | comp _ _ l r => exact ⟨l.1.trans r.1, r.2.trans l.2⟩
  | inv _ ih => exact ih.symm

/-- Forgetting the two additive objectives preserves the full budget
region whenever at least one proper decomposition exists. -/
theorem budget_iff (fee : Arc S → Nat) (b k : Nat) :
    (∃ p ∈ optimize E x y fee, (support p.path).card ≤ b ∧ peak p.path ≤ k) ↔
    (∃ layout, E.Accepts layout) ∧
      ∃ A : Finset G, A.card ≤ b ∧ S.Reach A k x y := by
  constructor
  · rintro ⟨p, _, size, cap⟩
    exact ⟨⟨_, (E.discover_iff _).mp p.layout.property⟩, _, size,
      ⟨System.widen (Finset.Subset.refl _) cap p.run⟩⟩
  · rintro ⟨⟨layout, ok⟩, A, size, ⟨run⟩⟩
    obtain ⟨word, good, sub, cap⟩ := (both_ways run).1
    let p : Plan E x y := ⟨⟨layout,(E.discover_iff _).mpr ok⟩,word,good⟩
    obtain ⟨q,mem,le⟩ := dominates_all fee p
    exact ⟨q,mem,le.1.trans ((Finset.card_le_card sub).trans size), le.2.1.trans cap⟩

end Foundation.Logic.Polygraph.Interaction.Discovery
