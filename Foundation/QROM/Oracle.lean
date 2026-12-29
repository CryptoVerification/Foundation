module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi

/-!
# A finite coherent XOR oracle

Registers are indexed by the input, the response word and untouched workspace.
Amplitudes are not normalized after projection: their squared mass includes
the probability of the branch, even for zero-probability outcomes.
-/

@[expose] public section

namespace QROM

open scoped Classical ENNReal
noncomputable section

variable {B I W Y : Type} {b : Nat}

/-- Computational basis of the entire register. -/
abbrev Basis (I : Type) (b : Nat) (W : Type) := I × BitVec b × W

/-- Total Born weight, including the probability of reaching the branch. -/
def mass [Fintype B] (ψ : B → ℂ) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (Complex.normSq (ψ x))

/-- Pure basis vector. -/
def ket (x : B) : B → ℂ := fun y => if y = x then 1 else 0

@[simp] theorem mass_ket [Fintype B] (x : B) : mass (ket x) = 1 := by
  simp [mass, ket, apply_ite]

@[simp] theorem mass_zero [Fintype B] : mass (0 : B → ℂ) = 0 := by simp [mass]

/-- A reversible complex-linear operation preserving squared norm. -/
structure Gate (B : Type) [Fintype B] where
  /-- Linear action on amplitudes. -/
  act : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)
  /-- Total weight is unchanged. -/
  preserves : ∀ ψ, mass (act ψ) = mass ψ

/-- Relabel the basis without measuring the state. -/
def permute [Fintype B] (e : B ≃ B) : Gate B where
  act :=
    { toFun := fun ψ => ψ ∘ e.symm
      invFun := fun ψ => ψ ∘ e
      left_inv := fun ψ => by funext i; simp
      right_inv := fun ψ => by funext i; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  preserves ψ := Equiv.sum_comp e.symm (fun i => ENNReal.ofReal (Complex.normSq (ψ i)))

@[simp] theorem permute_ket [Fintype B] (e : B ≃ B) (i : B) :
    (permute e).act (ket i) = ket (e i) := by
  funext j
  change ket i (e.symm j) = _
  simp [ket, e.symm_apply_eq]

/-- XOR a fixed function into the response word, preserving input and workspace. -/
def xor (H : I → BitVec b) (a : Basis I b W) : Basis I b W :=
  (a.1, a.2.1 ^^^ H a.1, a.2.2)

@[simp] theorem xor_twice (H : I → BitVec b) (a : Basis I b W) :
    xor H (xor H a) = a := by simp [xor, BitVec.xor_assoc]

/-- The same H acts linearly on every amplitude of a superposition. -/
def oracle [Fintype I] [Fintype W] (H : I → BitVec b) : Gate (Basis I b W) :=
  permute ⟨xor H, xor H, xor_twice H, xor_twice H⟩

theorem oracle_twice [Fintype I] [Fintype W] (H : I → BitVec b)
    (ψ : Basis I b W → ℂ) :
    (oracle H).act ((oracle H).act ψ) = ψ := by
  funext i
  exact congrArg ψ (xor_twice H i)

theorem read [Fintype I] [Fintype W] (H : I → BitVec b) (i : I) (w : W) :
    (oracle H).act (ket (i, 0, w)) = ket (i, H i, w) := by
  unfold oracle
  rw [permute_ket]
  change ket (xor H (i, 0, w)) = _
  simp [xor]

/-- Project onto one classical outcome while retaining coherence within its fibre. -/
def project (label : B → Y) (y : Y) (ψ : B → ℂ) : B → ℂ :=
  fun x => if label x = y then ψ x else 0

theorem project_ket (label : B → Y) (y : Y) (x : B) :
    project label y (ket x) = if label x = y then ket x else 0 := by
  funext z
  by_cases h : z = x
  · subst z
    split <;> simp_all [project, ket]
  · split <;> simp [project, ket, h]

/-- Summing over all outcomes restores the exact incoming probability mass. -/
theorem measurement [Fintype B] [Fintype Y] (label : B → Y) (ψ : B → ℂ) :
    ∑ y, mass (project label y ψ) = mass ψ := by
  unfold mass
  rw [Finset.sum_comm]
  simp [project, apply_ite]

end
end QROM
