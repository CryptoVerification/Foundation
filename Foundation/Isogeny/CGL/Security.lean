module

public import Foundation.Isogeny.CGL.Walk
public import Foundation.Probability.Events
public import Foundation.Crypto.Semantics.Asymptotic.Negligible

/-!
# Collision resistance of binary CGL

The graph problem is independent of the ordering of kernels and the message
encoding. Its answer may use any initial dart. With equal length bounds this
is the equal-degree version. The reduction preserves success probability.
-/

@[expose] public section

namespace CGL

open Foundation.Probability
open scoped ENNReal

variable {F M D : Type} [Field F]

/-- Injective input and digest formats. Tight equal bounds give fixed-size inputs. -/
structure Format (F M D : Type) where
  /-- Bit encoding of a message. -/
  encode : M ↪ List Bool
  /-- Encoding of the terminal j-invariant. -/
  output : F ↪ D
  /-- Minimum number of steps. -/
  low : Nat
  /-- Maximum number of steps. -/
  high : Nat
  /-- Every message respects both bounds. -/
  length : ∀ m, (encode m).length ∈ Set.Icc low high

/-- Fixed-width CGL, retaining both field coordinates of the j-invariant. -/
def fixed (F : Type) (n : Nat) : Format F (BitVec n) F where
  encode := ⟨bits, bits_injective⟩
  output := Function.Embedding.refl F
  low := n
  high := n
  length := by intro m; simp [bits]

/-- Raw binary strings of length at most n, with no padding ambiguity. -/
def bounded (F : Type) (n : Nat) : Format F {m : List Bool // m.length ≤ n} F where
  encode := ⟨Subtype.val, Subtype.val_injective⟩
  output := Function.Embedding.refl F
  low := 0
  high := n
  length := fun m => ⟨Nat.zero_le _, m.property⟩

variable (fmt : Format F M D) (root : Curve F → F) (E : Curve F)

/-- Hash including input and output formats. -/
def digest (m : M) : D := fmt.output (hash root E (fmt.encode m))

/-- The unkeyed collision game accepts two distinct messages with the same digest. -/
def Collision (z : M × M) : Prop :=
  z.1 ≠ z.2 ∧ digest fmt root E z.1 = digest fmt root E z.2

/-- The public postprocessing consists of two ordinary CGL evaluations,
retaining their dart labels rather than just their endpoints. -/
def paths (z : M × M) : List F × List F :=
  (path root E (fmt.encode z.1), path root E (fmt.encode z.2))

variable [Fintype F] [DecidableEq F]

/-- The graph problem. Neither the ordering of roots nor the initial excluded
dart occurs in this predicate. -/
def Diamond (v : F) (low high : Nat) (z : List F × List F) : Prop :=
  z.1 ≠ z.2 ∧ z.1.length ∈ Set.Icc low high ∧ z.2.length ∈ Set.Icc low high ∧
    ∃ w, Walk v none z.1 w ∧ Walk v none z.2 w

theorem Walk.unique {v x y : F} {back : Option F} {ds : List F}
    (h : Walk v back ds x) (k : Walk v back ds y) : x = y := by
  induction ds generalizing v back with
  | nil => exact Eq.trans (Eq.symm h) k
  | cons d ds ih => exact ih h.2.2.2 k.2.2.2

theorem collision_iff (P : Parameters root) (valid : Valid E) (z : M × M) :
    Collision fmt root E z ↔ Diamond E.digest fmt.low fmt.high (paths fmt root E z) := by
  have hx := P.correct valid (fmt.encode z.1) none (Or.inl rfl)
  have hy := P.correct valid (fmt.encode z.2) none (Or.inl rfl)
  constructor
  · rintro ⟨ne, he⟩
    refine ⟨fun h => ne (fmt.encode.injective (P.injective valid h)), ?_, ?_, _, hx, ?_⟩
    · change (path root E (fmt.encode z.1)).length ∈ _
      rw [path_length]
      exact fmt.length _
    · change (path root E (fmt.encode z.2)).length ∈ _
      rw [path_length]
      exact fmt.length _
    · exact (fmt.output.injective he).symm ▸ hy
  · rintro ⟨ne, _, _, w, hw, hw'⟩
    exact ⟨fun he => ne (congrArg (fun m => path root E (fmt.encode m)) he),
      congrArg fmt.output ((hx.unique hw).trans (hy.unique hw').symm)⟩

/-- Perfect transfer for every joint distribution, including correlated outputs. -/
theorem probability (P : Parameters root) (valid : Valid E) (A : PMF (M × M)) :
    eventProb A (Collision fmt root E) =
    eventProb (A.map (paths fmt root E)) (Diamond E.digest fmt.low fmt.high) := by
  rw [eventProb_map]
  exact eventProb_congr_of_support A fun z _ => collision_iff fmt root E P valid z

/-- The same equality for public random starting curves. -/
theorem random_start (P : Parameters root) (start : PMF (Curve F))
    (valid : ∀ C ∈ start.support, Valid C) (A : Curve F → PMF (M × M)) :
    eventProb (start.bind fun C => (A C).map (Prod.mk C))
      (fun z => Collision fmt root z.1 z.2) =
    eventProb (start.bind fun C => (A C).map fun z => (C, paths fmt root C z))
      (fun z => Diamond z.1.digest fmt.low fmt.high z.2) := by
  rw [eventProb_bind_eq, eventProb_bind_eq]
  apply tsum_congr
  intro C
  by_cases h : C ∈ start.support
  · simp only [eventProb_map]
    exact congrArg (start C * ·) (eventProb_congr_of_support _ fun z _ =>
      collision_iff fmt root C P (valid C h) z)
  · simp [PMF.mem_support_iff] at h
    simp [h]

section Family

variable {K X Y : Nat → Type} [∀ n, Field (K n)] [∀ n, Fintype (K n)]
    [∀ n, DecidableEq (K n)]
    (format : ∀ n, Format (K n) (X n) (Y n)) (order : ∀ n, Curve (K n) → K n)
    (start : ∀ n, Curve (K n))

/-- Collision resistance from the two-path assumption for an explicitly
chosen computational class. Closure only asks for two forward evaluations. -/
theorem secure (param : ∀ n, Parameters (order n)) (valid : ∀ n, Valid (start n))
    (admissible : (∀ n, PMF (X n × X n)) → Prop)
    (efficient : (∀ n, PMF (List (K n) × List (K n))) → Prop)
    (closed : ∀ A, admissible A → efficient fun n =>
      (A n).map (paths (format n) (order n) (start n)))
    (hard : ∀ B, efficient B → Negligible fun n =>
      eventProb (B n) (Diamond (start n).digest (format n).low (format n).high))
    (A : ∀ n, PMF (X n × X n)) (h : admissible A) :
    Negligible fun n => eventProb (A n) (Collision (format n) (order n) (start n)) := by
  apply Negligible.mono _ (hard _ (closed A h))
  exact fun n => (probability _ _ _ (param n) (valid n) (A n)).le

end Family
end CGL
