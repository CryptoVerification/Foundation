module

public import Foundation.Machine.Binary.Reduction
public import Foundation.Probability.Discrete

/-!
# Security bounds through three games
-/

@[expose] public section

namespace CryptoLogic.ThreeGames

open Machine Foundation.Probability
open scoped ENNReal

/-- A Boolean challenge experiment with a probabilistic Boolean distinguisher. -/
abbrev Game := Nat → (Bool → ProbComp Bool) → ProbComp Bool

/-- The advantage is the gap between the games' probabilities of returning true. -/
noncomputable def goal (g h : Game) : CryptoGoal where
  Instance := fun _ => Unit
  Adversary := fun _ _ => Bool → ProbComp Bool
  advantage := fun n _ A => probabilityGap (eventProb (g n A) (· = true))
    (eventProb (h n A) (· = true))

/-- All games expose the same finite challenge/answer protocol. -/
def interface (g h : Game) : MachineAdversaryInterface (goal g h) where
  Request := fun _ _ => Bool
  Response := fun _ _ => Bool
  instanceEncoding := fun _ => FiniteBitEncoding.unit
  requestEncoding := fun _ _ => FiniteBitEncoding.bool
  responseEncoding := fun _ _ => FiniteBitEncoding.bool
  fallback := fun _ _ => false
  assemble := fun _ _ respond => respond

/-- The two-game goal with the common machine interface and polynomial resources. -/
noncomputable def object (g h : Game) : SecurityObject :=
  SecurityObject.ppt (goal g h) (interface g h)

/-- Identity code is a resource-certified branch between experiment pairs.
There is no claim that the new pair alone bounds the old advantage. -/
noncomputable def branch (g h j k : Game) : CertifiedTransform (object g h) (object j k) where
  transform := ⟨fun I => I, fun _ A => A⟩
  compiler := .identity
  budget := fun p => p.budget
  polynomial := fun p => p.polynomial
  halts := fun p => p.halts
  realizes := fun _ _ _ h => h
  admissible := by
    intro F A hA
    obtain ⟨p, q, size, hq, hp, hs, hr⟩ := hA
    exact ⟨p, q, ⟨size.limit, fun n request => size.length_le n request⟩, hq, hp, hs, hr⟩

/-- The concrete two-assumption hybrid step. No independence is needed. -/
noncomputable def reduction (g₀ g₁ g₂ : Game) :
    CertifiedBinaryReduction (object g₀ g₂) (object g₀ g₁) (object g₁ g₂) where
  left := branch g₀ g₂ g₀ g₁
  right := branch g₀ g₂ g₁ g₂
  leftLoss := AdvantageBound.id
  rightLoss := AdvantageBound.id
  leftNegligible := AdvantageBound.id_preservesNegligible
  rightNegligible := AdvantageBound.id_preservesNegligible
  advantage_le := fun _ _ _ => probabilityGap.triangle _ _ _

theorem secure (g₀ g₁ g₂ : Game) (F : InstanceFamily (goal g₀ g₂))
    (h₀₁ : (object g₀ g₁).Secure F) (h₁₂ : (object g₁ g₂).Secure F) :
    (object g₀ g₂).Secure F := (reduction g₀ g₁ g₂).secure F h₀₁ h₁₂

end CryptoLogic.ThreeGames
