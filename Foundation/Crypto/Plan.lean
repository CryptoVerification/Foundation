module

public import Foundation.Crypto.Code

/-!
# Branching plans and their outputs

Ordered plans for unary and binary rules. Each path emits a program, including repeated
occurrences of the same input position.
-/

@[expose] public section

namespace Crypto

/-- A pure plan. Hypotheses cache their machine index so running the plan
never evaluates the semantic context to discover an output code's type. -/
inductive Plan (K : CodeSystem) {length : Nat} (machines : Fin length → K.Machine) :
    K.Machine → Type where
  /-- Emit the input program at position `i`, with evidence of machine agreement. -/
  | hypothesis (i : Fin length) (m : K.Machine) (agrees : m = machines i) : Plan K machines m
  /-- Compile once and pass the result to the child plan. -/
  | unary {m n} : Compiler K m n → Plan K machines n → Plan K machines m
  /-- Compile the input separately for each branch and concatenate their outputs in order. -/
  | binary {m n k} : Compiler K m n → Compiler K m k →
      Plan K machines n → Plan K machines k → Plan K machines m

namespace Plan

variable {K : CodeSystem} {length targetLength : Nat}
  {machines : Fin length → K.Machine} {targets : Fin targetLength → K.Machine}

/-- An output code with its machine index and the position of the receiving hypothesis. -/
abbrev Output (K : CodeSystem) (length : Nat) := Fin length × (Sigma K.Code)

/-- A hypothesis position and the typed compiler from the source to the machine at that leaf. -/
abbrev Path (K : CodeSystem) (length : Nat) (source : K.Machine) :=
  Fin length × (Sigma (Compiler K source))

/-- Emit code at each leaf, traversing the left branch of a binary rule first. -/
def run {m} : Plan K machines m → K.Code m → List (Output K length)
  | .hypothesis i m _, code => [(i, ⟨m, code⟩)]
  | .unary c child, code => child.run (c.run code)
  | .binary c d left right, code => left.run (c.run code) ++ right.run (d.run code)

/-- List each leaf and the composite compiler from the root to that leaf. -/
def paths {m} : Plan K machines m → List (Path K length m)
  | .hypothesis i m _ => [(i, ⟨m, .identity m⟩)]
  | .unary c child => child.paths.map fun (i, ⟨n, d⟩) => (i, ⟨n, .comp c d⟩)
  | .binary c d left right =>
      (left.paths.map fun (i, ⟨n, e⟩) => (i, ⟨n, .comp c e⟩)) ++
      (right.paths.map fun (i, ⟨n, e⟩) => (i, ⟨n, .comp d e⟩))

@[simp] theorem paths_unary {m n} (c : Compiler K m n) (child : Plan K machines n) :
    (Plan.unary c child).paths =
      child.paths.map (fun (i, ⟨n, d⟩) => (i, ⟨n, .comp c d⟩)) := rfl

@[simp] theorem paths_binary {m n k} (c : Compiler K m n) (d : Compiler K m k)
    (left : Plan K machines n) (right : Plan K machines k) :
    (Plan.binary c d left right).paths =
      (left.paths.map (fun (i, ⟨n, e⟩) => (i, ⟨n, .comp c e⟩))) ++
      (right.paths.map (fun (i, ⟨n, e⟩) => (i, ⟨n, .comp d e⟩))) := rfl

/-- The hypothesis position of the leftmost leaf. -/
def first {m} : Plan K machines m → Fin length
  | .hypothesis i _ _ => i
  | .unary _ child => child.first
  | .binary _ _ left _ => left.first

/-- Every cached path generates exactly the recursively emitted code. -/
theorem paths_run {m} (plan : Plan K machines m) (code : K.Code m) :
    plan.paths.map (fun (i, ⟨n, c⟩) => (i, ⟨n, c.run code⟩)) = plan.run code := by
  induction plan with
  | hypothesis i m h => rfl
  | unary c child ih =>
      simp only [paths, run, List.map_map]
      exact ih (c.run code)
  | binary c d left right hl hr =>
      simp only [paths, run, List.map_append, List.map_map]
      exact congrArg₂ (· ++ ·) (hl (c.run code)) (hr (d.run code))

/-- Substitution respects the machine type of every replaced hypothesis. -/
def substitute {m} (plan : Plan K machines m)
    (replacement : ∀ i, Plan K targets (machines i)) : Plan K targets m :=
  match plan with
  | .hypothesis i m h => h.symm ▸ replacement i
  | .unary c child => .unary c (child.substitute replacement)
  | .binary c d left right =>
      .binary c d (left.substitute replacement) (right.substitute replacement)

/-- Interpret replacement plans at the original leaves, preserving their
machine indices rather than casting an arbitrary packed output. -/
def runWith {m} (plan : Plan K machines m)
    (replacement : ∀ i, Plan K targets (machines i)) (code : K.Code m) :
    List (Output K targetLength) :=
  match plan with
  | .hypothesis i m h => (h.symm ▸ replacement i).run code
  | .unary c child => child.runWith replacement (c.run code)
  | .binary c d left right =>
      left.runWith replacement (c.run code) ++ right.runWith replacement (d.run code)

theorem run_substitute {m} (plan : Plan K machines m)
    (replacement : ∀ i, Plan K targets (machines i)) (code : K.Code m) :
    (plan.substitute replacement).run code = plan.runWith replacement code := by
  induction plan with
  | hypothesis i m h => rfl
  | unary c child ih => exact ih (c.run code)
  | binary c d left right hl hr => exact congrArg₂ (· ++ ·) (hl (c.run code)) (hr (d.run code))

/-- Renaming assumption positions changes only the indices of the outputs.
The program at each occurrence is unchanged, even for a non-injective map. -/
theorem run_reindex {n k : Nat} {N : Fin k → K.Machine} (index : Fin n → Fin k)
    {m} (t : Plan K (fun i => N (index i)) m) (code : K.Code m) :
    (t.substitute (targets := N) (fun i => .hypothesis (index i) _ rfl)).run code =
      (t.run code).map (fun x => (index x.1, x.2)) := by
  induction t with
  | hypothesis i m h => subst m; rfl
  | unary c _ ih => exact ih (c.run code)
  | binary c d _ _ ih jh =>
      simp only [substitute, run, List.map_append, ih, jh]

theorem paths_pos {m} (t : Plan K machines m) : 0 < t.paths.length := by
  induction t with
  | hypothesis => exact Nat.zero_lt_one
  | unary c child ih => simpa only [paths_unary, List.length_map] using ih
  | binary c d l r hl hr =>
      simp only [paths_binary, List.length_append, List.length_map]
      omega

theorem run_length {m} (plan : Plan K machines m) (code : K.Code m) :
    (plan.run code).length = plan.paths.length := by
  rw [← plan.paths_run, List.length_map]

theorem run_ne_nil {m} (plan : Plan K machines m) (code : K.Code m) : plan.run code ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [run_length]
  exact plan.paths_pos

end Plan
end Crypto
