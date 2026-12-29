module

public import Foundation.UC.PPT.Policy

/-!
# Polynomial bounds for every finite UC network

A converter is charged per activation. An environment pays that charge at every call.
Initialization is paid once, including for local systems in the two hybrids.
-/

@[expose] public section

namespace UC.PPT

open CHK.PPT

variable {H A B : Nat → Port} {I J K : Port} {m n : Nat}

/-- The same bound covers initialization and any single activation. -/
def AgentBound (a : Converter I J) (t : Nat) : Prop :=
  Samples a.init t ∧ ∀ q s, Cost (a.act q s) t

/-- Cover both entry points, including calls to any installed converters. -/
def LocalBound (W : World I J) (t : Nat) : Prop :=
  Samples W.init t ∧ (∀ q s, Samples (W.honest q s) t) ∧
    ∀ q s, Samples (W.adversary q s) t

theorem Agent.polynomial {a : Agents A B} (h : Agent a) :
    ∃ t, PolynomiallyBounded t ∧ ∀ n, AgentBound (a n) (t n) := by
  induction h with
  | code i j p =>
    refine ⟨_, p.polynomial, fun n => ⟨(Samples.pure _).mono (Nat.zero_le _), ?_⟩⟩
    intro q s
    exact (script_cost i (p.depth n _)).bind (n := 0) fun _ => .done _
  | copy A =>
    refine ⟨_, .const 1, fun n => ⟨(Samples.pure _).mono (Nat.zero_le _), ?_⟩⟩
    intro q s
    exact Cost.ask (I := A n) q fun _ => .done _
  | seq _ _ ih ik =>
    obtain ⟨u, hu, a⟩ := ih
    obtain ⟨v, hv, b⟩ := ik
    refine ⟨_, (hu.add hv).add (hv.mul (hu.add (.const 1))), fun n => ⟨?_, ?_⟩⟩
    · exact ((a n).1.bind fun s => (b n).1.map (s, ·)).mono (Nat.le_add_right _ _)
    · intro q s
      exact ((((b n).2 q s.2).inline (a n).2 s.1).bind (n := 0)
        fun _ => .done _).mono (Nat.le_add_left _ _)
  | par _ _ ih ik =>
    obtain ⟨u, hu, a⟩ := ih
    obtain ⟨v, hv, b⟩ := ik
    refine ⟨_, hu.add hv, fun n => ⟨(a n).1.bind fun s => (b n).1.map (s, ·), ?_⟩⟩
    rintro (q | q) s
    · exact (((a n).2 q s.1).left _ |>.bind (n := 0) fun _ => .done _).mono
        (Nat.le_add_right _ _)
    · exact (((b n).2 q s.2).right _ |>.bind (n := 0) fun _ => .done _).mono
        (Nat.le_add_left _ _)

theorem Local.polynomial {R : Family H A} (h : Local R) :
    ∃ t, PolynomiallyBounded t ∧ ∀ n, LocalBound (R n) (t n) := by
  induction h with
  | code i j p q =>
    refine ⟨_, p.polynomial.add q.polynomial, fun n =>
      ⟨(Samples.pure _).mono (Nat.zero_le _), ?_, ?_⟩⟩
    · intro x s
      exact ((local_cost (p.depth n _)).map _).mono (Nat.le_add_right _ _)
    · intro x s
      exact ((local_cost (q.depth n _)).map _).mono (Nat.le_add_left _ _)
  | plug _ ha ih =>
    obtain ⟨u, hu, r⟩ := ih
    obtain ⟨v, hv, a⟩ := ha.polynomial
    refine ⟨_, (hu.add hv).add (hv.mul (hu.add (.const 1))), fun n => ⟨?_, ?_, ?_⟩⟩
    · exact ((r n).1.bind fun s => (a n).1.map (s, ·)).mono (Nat.le_add_right _ _)
    · intro q s
      exact (((r n).2.1 q s.1).map _).mono ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · intro q s
      exact ((((a n).2 q s.2).run (r n).2.2 s.1).map _).mono (Nat.le_add_left _ _)
  | par _ _ ih ik =>
    obtain ⟨u, hu, r⟩ := ih
    obtain ⟨v, hv, w⟩ := ik
    refine ⟨_, hu.add hv, fun n => ⟨(r n).1.bind fun s => (w n).1.map (s, ·), ?_, ?_⟩⟩
    · rintro (q | q) s
      · exact (((r n).2.1 q s.1).map _).mono (Nat.le_add_right _ _)
      · exact (((w n).2.1 q s.2).map _).mono (Nat.le_add_left _ _)
    · rintro (q | q) s
      · exact (((r n).2.2 q s.1).map _).mono (Nat.le_add_right _ _)
      · exact (((w n).2.2 q s.2).map _).mono (Nat.le_add_left _ _)
  | swap _ ih =>
    obtain ⟨u, hu, r⟩ := ih
    exact ⟨u, hu, fun n => ⟨(r n).1, (r n).2.2, (r n).2.1⟩⟩

private theorem pull_cost {L : Port} {T : Type} {μ : PMF T}
    {a : Service (I ⊞ J) (K ⊞ L) T} {Z : Environment K L}
    (hz : Cost Z m) (hi : Samples μ n) (ha : ∀ q t, Cost (a q t) (n + 1)) :
    Cost (World.pull μ a Z) (n + m * (n + 1 + 1)) :=
  .draw hi fun t => (hz.inline ha t).bind (n := 0) fun _ => .done _

theorem Test.polynomial {Z : Tests H A} (h : Test Z) :
    ∃ t, PolynomiallyBounded t ∧ ∀ n, Cost (Z n) (t n) := by
  induction h with
  | code i j p =>
    exact ⟨_, p.polynomial, fun n =>
      (script_cost (.sum i j) (p.depth n _)).bind (n := 0) fun _ => .done _⟩
  | swap _ ih =>
    obtain ⟨t, ht, k⟩ := ih
    exact ⟨t, ht, fun n => (k n).swap⟩
  | pull x _ ih =>
    obtain ⟨t, ht, k⟩ := ih
    obtain ⟨u, hu, a⟩ := x.polynomial
    refine ⟨_, hu.add (ht.mul ((hu.add (.const 1)).add (.const 1))), fun n =>
      pull_cost (k n) (a n).1 ?_⟩
    rintro (q | q) s
    · exact (Cost.ask _ (fun _ => .done _)).mono (Nat.succ_pos _)
    · exact (((a n).2 q s).right _).mono (Nat.le_succ _)
  | right x _ ih =>
    obtain ⟨t, ht, k⟩ := ih
    obtain ⟨u, hu, a⟩ := x.polynomial
    refine ⟨_, hu.add (ht.mul ((hu.add (.const 1)).add (.const 1))), fun n =>
      pull_cost (k n) (a n).1 ?_⟩
    rintro ((q | q) | (q | q)) s
    · exact (Cost.ask _ (fun _ => .done _)).mono (Nat.succ_pos _)
    · exact (Cost.draw ((a n).2.1 q s) fun _ => .done _).mono (Nat.le_succ _)
    · exact (Cost.ask _ (fun _ => .done _)).mono (Nat.succ_pos _)
    · exact (Cost.draw ((a n).2.2 q s) fun _ => .done _).mono (Nat.le_succ _)
  | left x _ ih =>
    obtain ⟨t, ht, k⟩ := ih
    obtain ⟨u, hu, a⟩ := x.polynomial
    refine ⟨_, hu.add (ht.mul ((hu.add (.const 1)).add (.const 1))), fun n =>
      pull_cost (k n) (a n).1 ?_⟩
    rintro ((q | q) | (q | q)) s
    · exact (Cost.draw ((a n).2.1 q s) fun _ => .done _).mono (Nat.le_succ _)
    · exact (Cost.ask _ (fun _ => .done _)).mono (Nat.succ_pos _)
    · exact (Cost.draw ((a n).2.2 q s) fun _ => .done _).mono (Nat.le_succ _)
    · exact (Cost.ask _ (fun _ => .done _)).mono (Nat.succ_pos _)

/-- One polynomial for the entire closed experiment, including nested calls and setup. -/
theorem experiment {R : Family H A} {a : Agents A B} {Z : Tests H B}
    (hr : Local R) (ha : Agent a) (hz : Test Z) :
    ∃ t, PolynomiallyBounded t ∧ ∀ n, Samples (((R n).plug (a n)).exec (Z n)) (t n) := by
  obtain ⟨u, hu, w⟩ := (hr.plug ha).polynomial
  obtain ⟨t, ht, k⟩ := hz.polynomial
  refine ⟨_, hu.add (ht.mul (hu.add (.const 1))), fun n => (w n).1.bind fun s => ?_⟩
  refine ((k n).run (h := ((R n).plug (a n)).handler) (n := u n) ?_ s).map Prod.fst
  rintro (q | q) st
  · exact (w n).2.1 q st
  · exact (w n).2.2 q st

end UC.PPT
