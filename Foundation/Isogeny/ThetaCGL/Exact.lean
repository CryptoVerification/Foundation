module

public import Foundation.Isogeny.CGL.Exceptional
public import Foundation.Isogeny.ThetaCGL.QuarticSecurity

/-!
# Theta-CGL with exactly one binary edge per input bit

The final normalized point determines the two pending quotients when
the path is known. Thus a collision already gives *distinct* walks before
taking these extra quotients. This also covers empty and one-bit messages.
-/

@[expose] public section

namespace ThetaCGL.Exact

open CGL (Curve Format)
open Foundation.Probability

variable {F M D : Type} [Field F]

/-- One quotient per bit, with no extra terminal kernels. -/
def walk (sqrt : F → F) (t : Point F) (s : F) : List Bool → List F
  | [] => []
  | b :: bs => s :: walk sqrt (step sqrt t b) (s * factor t) bs

theorem length (sqrt : F → F) (t : Point F) (s : F) (m : List Bool) :
    (walk sqrt t s m).length = m.length := by
  induction m generalizing t s with
  | nil => rfl
  | cons b bs ih => rw [walk, List.length_cons, ih, List.length_cons]

/-- Reconstruct the two terminal kernels from the last scale and the output. -/
def extend (s z : F) : List F → List F
  | [] => [s, s * (2 / (1 + z ^ 2)) ^ 2]
  | r :: rs => r :: extend (r * (2 / (1 + 2 * z / (1 + z ^ 2))) ^ 2) z rs

/-- j-invariant of the curve determined by a normalized theta null point. -/
def digest (z : F) := (legendre 1 ((2 * z / (1 + z ^ 2)) ^ 2)).digest

private theorem scale {s : F} (hs : s ≠ 0) (u : F) :
    (legendre s u).digest = (legendre 1 u).digest := by
  have e : legendre s u =
      ⟨s * (legendre 1 u).a, s ^ 2 * (legendre 1 u).b⟩ := by
    simp [legendre]
    ring
  rw [e, Curve.digest, Curve.scale _ _ hs]
  rfl

section Walk

variable [Fintype F] [DecidableEq F] {sqrt : F → F} {t : Point F} {s : F}
variable (P : Parameters sqrt) (ok : State t s)
include P ok

theorem legal (m : List Bool) : Legal (legendre s (lambda t)) (walk sqrt t s m) := by
  induction m generalizing t s with
  | nil => trivial
  | cons b bs ih =>
    rw [walk, Legal, P.quotient ok b]
    exact ⟨ok.2.1, (legendre_roots _ _).value, ih (P.next ok b)⟩

theorem endpoint (m : List Bool) :
    (follow (legendre s (lambda t)) (walk sqrt t s m)).digest = digest (hash sqrt t m) := by
  induction m generalizing t s with
  | nil =>
    change (legendre s (lambda t)).digest = digest (normalize t)
    rw [scale ok.2.1, ok.1.chart.1]
    rfl
  | cons b bs ih =>
    rw [walk]
    change (follow (move (legendre s (lambda t)) s)
      (walk sqrt (step sqrt t b) (s * factor t) bs)).digest = _
    rw [P.quotient ok b]
    exact ih (P.next ok b)

theorem extension (m : List Bool) :
    extend s (hash sqrt t m) (walk sqrt t s m) = kernels sqrt t s m := by
  induction m generalizing t s with
  | nil =>
    rw [walk, extend, kernels, ok.1.chart.2]
    rfl
  | cons b bs ih =>
    rw [walk, extend, kernels, ← ih (P.next ok b)]
    cases bs with
    | nil =>
      change s :: extend (s * (2 / (1 + 2 * normalize (step sqrt t b) /
        (1 + normalize (step sqrt t b) ^ 2))) ^ 2) _ _ = _
      rw [ok.1.back P.nonzero (P.square ok) b, ok.1.chart.2]
      rfl
    | cons => rfl

/-- At any fixed normalized output the unextended walks are injective. -/
theorem separate {m n : List Bool} (out : hash sqrt t m = hash sqrt t n)
    (eq : walk sqrt t s m = walk sqrt t s n) : m = n := by
  apply P.injective ok
  rw [← extension P ok, ← extension P ok, eq, out]

end Walk

variable (fmt : Format F M D) (sqrt : F → F) (t : Point F)

/-- The two evaluations with no terminal padding. -/
def paths (z : M × M) : List F × List F :=
  (walk sqrt t 1 (fmt.encode z.1), walk sqrt t 1 (fmt.encode z.2))

/-- Projection of the two exact-length walks to the ordinary dart labels. -/
def darts (z : M × M) : List F × List F :=
  let w := paths fmt sqrt t z
  (project (start t) w.1, project (start t) w.2)

/-- Only the sources of these actual quotients need to be generic. -/
def Exceptional (z : M × M) : Prop :=
  let w := paths fmt sqrt t z
  ¬ (Clean (start t) w.1 ∧ Clean (start t) w.2)

variable [Fintype F] [DecidableEq F] (P : Parameters sqrt) (ok : State t 1)
include P ok

theorem transfer (z : M × M) (h : Collision fmt sqrt t z) :
    TwoWalks (start t) fmt.low fmt.high (paths fmt sqrt t z) := by
  have out := fmt.output.injective h.2
  refine ⟨fun eq => h.1 (fmt.encode.injective (separate P ok out eq)), ?_, ?_,
    legal P ok _, legal P ok _, ?_⟩
  · simp only [paths, length]
    exact fmt.length _
  · simp only [paths, length]
    exact fmt.length _
  · simp only [paths, start, endpoint P ok, out]

theorem probability (A : PMF (M × M)) :
    eventProb A (Collision fmt sqrt t) ≤
      eventProb (A.map (paths fmt sqrt t)) (TwoWalks (start t) fmt.low fmt.high) := by
  rw [eventProb_map]
  exact eventProb_mono A (transfer fmt sqrt t P ok)

theorem standard_bound (A : PMF (M × M)) :
    eventProb A (Collision fmt sqrt t) ≤
      eventProb (A.map (darts fmt sqrt t)) (CGL.Diamond (start t).digest fmt.low fmt.high) +
      eventProb A (Exceptional fmt sqrt t) := by
  rw [eventProb_map]
  apply le_trans _ (eventProb_or_le _ _ _)
  apply eventProb_mono
  intro z h
  by_cases bad : Exceptional fmt sqrt t z
  · exact Or.inr bad
  obtain ⟨ca, cb⟩ := not_not.mp bad
  obtain ⟨ne, ha, hb, a, b, he⟩ := transfer fmt sqrt t P ok z h
  left
  refine ⟨fun e => ne (ca.injective a b P.odd ok.2.2 e), ?_, ?_, _,
    ca.walk a P.odd ok.2.2 none (Or.inl rfl), ?_⟩
  · unfold darts
    rw [project_length]
    exact ha
  · unfold darts
    rw [project_length]
    exact hb
  · rw [he]
    exact cb.walk b P.odd ok.2.2 none (Or.inl rfl)

omit P ok in
/-- Collision resistance under the same-length rooted walk assumption. -/
theorem secure {K X Y : Nat → Type} [∀ n, Field (K n)] [∀ n, Fintype (K n)]
    [∀ n, DecidableEq (K n)] (format : ∀ n, Format (K n) (X n) (Y n))
    (root : ∀ n, K n → K n) (init : ∀ n, Point (K n))
    (param : ∀ n, Parameters (root n)) (valid : ∀ n, State (init n) 1)
    (admissible : (∀ n, PMF (X n × X n)) → Prop)
    (efficient : (∀ n, PMF (List (K n) × List (K n))) → Prop)
    (closed : ∀ A, admissible A → efficient fun n =>
      (A n).map (paths (format n) (root n) (init n)))
    (hard : ∀ B, efficient B → Negligible fun n =>
      eventProb (B n) (TwoWalks (start (init n)) (format n).low (format n).high))
    (A : ∀ n, PMF (X n × X n)) (h : admissible A) :
    Negligible fun n => eventProb (A n) (Collision (format n) (root n) (init n)) :=
  Negligible.mono (fun n => probability _ _ _ (param n) (valid n) (A n)) (hard _ (closed A h))

end ThetaCGL.Exact

namespace ThetaCGL.Quartic.Exact

open Foundation.Probability

variable {F : Type} [Field F] [DecidableEq F] (root : F → F) (i : F) (t : Point F) (n : Nat)

/-- Exactly two binary edges for each block processed by Algorithm 5. -/
def paths (z : BitVec (2 * n) × BitVec (2 * n)) : List F × List F :=
  (ThetaCGL.Exact.walk (square root) t 1 (translate root i t 1 (blocks z.1)),
    ThetaCGL.Exact.walk (square root) t 1 (translate root i t 1 (blocks z.2)))

variable [Fintype F] {root i t} (Q : Parameters root i) (ok : State t 1)
include Q ok

theorem probability (A : PMF (BitVec (2 * n) × BitVec (2 * n))) :
    eventProb A (Collision root i t n) ≤
      eventProb (A.map (paths root i t n)) (TwoWalks (start t) (2 * n) (2 * n)) := by
  apply le_trans _ (ThetaCGL.Exact.probability (format Q ok n) _ t Q.binary ok A)
  exact eventProb_mono _ fun z => (equivalent n Q ok z).mp

omit Q ok in
/-- Collision resistance of the fourth-root evaluator at the actual binary length. -/
theorem secure {K : Nat → Type} [∀ j, Field (K j)] [∀ j, DecidableEq (K j)]
    [∀ j, Fintype (K j)] (size : Nat → Nat) (fourth : ∀ j, K j → K j)
    (imag : ∀ j, K j) (init : ∀ j, Point (K j)) (param : ∀ j, Parameters (fourth j) (imag j))
    (valid : ∀ j, State (init j) 1)
    (admissible : (∀ j, PMF (BitVec (2 * size j) × BitVec (2 * size j))) → Prop)
    (efficient : (∀ j, PMF (List (K j) × List (K j))) → Prop)
    (closed : ∀ A, admissible A → efficient fun j =>
      (A j).map (paths (fourth j) (imag j) (init j) (size j)))
    (hard : ∀ B, efficient B → Negligible fun j =>
      eventProb (B j) (TwoWalks (start (init j)) (2 * size j) (2 * size j)))
    (A : ∀ j, PMF (BitVec (2 * size j) × BitVec (2 * size j))) (h : admissible A) :
    Negligible fun j => eventProb (A j) (Collision (fourth j) (imag j) (init j) (size j)) :=
  Negligible.mono (fun j => probability _ (param j) (valid j) (A j)) (hard _ (closed A h))

end ThetaCGL.Quartic.Exact

namespace ThetaCGL

open CGL (Curve Format Valid)
open Foundation.Probability

variable {F M D : Type} [Field F] [Fintype F] [DecidableEq F]

/-- No exception term is needed in this congruence class. -/
theorem Legal.clean {E : Curve F} {rs : List F} (h : Legal E rs) (v : Valid E)
    (modulus : ringChar F % 12 = 1) (hq : Fintype.card F = ringChar F ^ 2) :
    Clean E rs := by
  induction rs generalizing E with
  | nil => trivial
  | cons r rs ih =>
    exact ⟨v.generic modulus hq, ih h.2.2 (valid_move (by omega) v h.2.1)⟩

namespace Exact

theorem standard (fmt : Format F M D) {sqrt : F → F} {t : Point F}
    (P : Parameters sqrt) (ok : State t 1) (modulus : ringChar F % 12 = 1)
    (A : PMF (M × M)) :
    eventProb A (Collision fmt sqrt t) ≤
      eventProb (A.map (darts fmt sqrt t)) (CGL.Diamond (start t).digest fmt.low fmt.high) := by
  have h : Exceptional fmt sqrt t = fun _ => False := by
    funext z
    apply propext
    exact iff_false_intro fun e => e
      ⟨(legal P ok _).clean ok.2.2 modulus P.quadratic,
        (legal P ok _).clean ok.2.2 modulus P.quadratic⟩
  simpa only [h, eventProb_false, add_zero] using standard_bound fmt sqrt t P ok A

/-- Security from the ordinary CGL assumption at identical lengths. -/
theorem standard_secure {K X Y : Nat → Type} [∀ n, Field (K n)] [∀ n, Fintype (K n)]
    [∀ n, DecidableEq (K n)] (format : ∀ n, Format (K n) (X n) (Y n))
    (root : ∀ n, K n → K n) (init : ∀ n, Point (K n))
    (param : ∀ n, Parameters (root n)) (valid : ∀ n, State (init n) 1)
    (modulus : ∀ n, ringChar (K n) % 12 = 1)
    (admissible : (∀ n, PMF (X n × X n)) → Prop)
    (efficient : (∀ n, PMF (List (K n) × List (K n))) → Prop)
    (closed : ∀ A, admissible A → efficient fun n =>
      (A n).map (darts (format n) (root n) (init n)))
    (hard : ∀ B, efficient B → Negligible fun n =>
      eventProb (B n) (CGL.Diamond (start (init n)).digest (format n).low (format n).high))
    (A : ∀ n, PMF (X n × X n)) (h : admissible A) :
    Negligible fun n => eventProb (A n) (Collision (format n) (root n) (init n)) :=
  Negligible.mono (fun n => standard _ (param n) (valid n) (modulus n) (A n)) (hard _ (closed A h))

end Exact

theorem Quartic.Exact.standard {root : F → F} {i : F} {t : Point F} (n : Nat)
    (Q : Quartic.Parameters root i) (ok : State t 1) (modulus : ringChar F % 12 = 1)
    (A : PMF (BitVec (2 * n) × BitVec (2 * n))) :
    eventProb A (Quartic.Collision root i t n) ≤
      eventProb (A.map (Exact.darts (Quartic.format Q ok n) (Quartic.square root) t))
        (CGL.Diamond (start t).digest (2 * n) (2 * n)) := by
  apply le_trans _ (ThetaCGL.Exact.standard (Quartic.format Q ok n) Q.binary ok modulus A)
  exact eventProb_mono _ fun z => (Quartic.equivalent n Q ok z).mp

/-- Degree-four security from the ordinary CGL assumption at two edges per block. -/
theorem Quartic.Exact.standard_secure {K : Nat → Type} [∀ j, Field (K j)]
    [∀ j, DecidableEq (K j)] [∀ j, Fintype (K j)] (size : Nat → Nat)
    (fourth : ∀ j, K j → K j) (imag : ∀ j, K j) (init : ∀ j, Point (K j))
    (param : ∀ j, Quartic.Parameters (fourth j) (imag j))
    (valid : ∀ j, State (init j) 1) (modulus : ∀ j, ringChar (K j) % 12 = 1)
    (admissible : (∀ j, PMF (BitVec (2 * size j) × BitVec (2 * size j))) → Prop)
    (efficient : (∀ j, PMF (List (K j) × List (K j))) → Prop)
    (closed : ∀ A, admissible A → efficient fun j =>
      (A j).map (Exact.darts (Quartic.format (param j) (valid j) (size j))
        (Quartic.square (fourth j)) (init j)))
    (hard : ∀ B, efficient B → Negligible fun j =>
      eventProb (B j) (CGL.Diamond (start (init j)).digest (2 * size j) (2 * size j)))
    (A : ∀ j, PMF (BitVec (2 * size j) × BitVec (2 * size j))) (h : admissible A) :
    Negligible fun j => eventProb (A j)
      (Quartic.Collision (fourth j) (imag j) (init j) (size j)) :=
  Negligible.mono (fun j => standard _ (param j) (valid j) (modulus j) (A j))
    (hard _ (closed A h))

end ThetaCGL
