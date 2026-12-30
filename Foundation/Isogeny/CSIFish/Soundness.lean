module

public import Foundation.Isogeny.CSIFish.Protocol

/-!
# Special soundness for the twisted multi-target relation

The target is a relation between two *distinct indices*. Their displayed
curves may coincide. In particular the proof never conditions key generation
on the absence of repeated entries.
-/

@[expose] public section

namespace CSIFish.Suite

open Foundation.Probability FiatShamir
open scoped Classical
noncomputable section

variable (P : Suite)

/-- Two signed indices and a scalar transporting the first curve to the second. -/
abbrev Witness := P.Index × P.Index × P.G

/-- The twisted MT-GAIP relation of §5.2. -/
def relates (x : P.Key) (w : P.Witness) : Prop :=
  w.1 ≠ w.2.1 ∧ P.act w.2.2 (P.select x w.1) = P.select x w.2.1

private theorem transport (r s : P.G) (x y : P.Curve) (h : P.act r x = P.act s y) :
    P.act (r - s) x = y := by
  rw [sub_eq_neg_add, P.add, h, ← P.add, neg_add_cancel, P.zero]

/-- Coordinates at which the two challenge vectors differ. -/
def differences (c d : P.Challenge) :=
  Finset.univ.filter fun i => c i ≠ d i

/-- The two-opening map uses the first differing parallel round. -/
def openings (c : P.Challenge) (σ : P.Signature) (d : P.Challenge) (τ : P.Signature) :
    Option P.Witness :=
  if h : (P.differences c d).Nonempty then
    let i := (P.differences c d).min' h
    some (c i, d i, σ.1 i - τ.1 i)
  else none

/-- The two openings need not be sampled from the honest key distribution. -/
theorem opening_valid (x : P.Key) (u : P.Commitment) (c : P.Challenge) (σ : P.Signature)
    (d : P.Challenge) (τ : P.Signature) (ne : c ≠ d)
    (hc : P.check x u c σ = true) (hd : P.check x u d τ = true) :
    ∃ w, P.openings c σ d τ = some w ∧ P.relates x w := by
  obtain ⟨rfl, h⟩ := of_decide_eq_true hc
  obtain ⟨rfl, h'⟩ := of_decide_eq_true hd
  have diff : (P.differences σ.2 τ.2).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := (P.differences σ.2 τ.2).min' diff
  rw [openings, dif_pos diff]
  exact ⟨_, rfl, (Finset.mem_filter.mp (Finset.min'_mem _ diff)).2,
    P.transport (σ.1 i) (τ.1 i) _ _ (congrFun (h.trans h'.symm) i)⟩

/-- Special soundness for all challenge vectors and all public inputs. -/
def sound : P.protocol.SpecialSoundness P.relates where
  extract := fun _ _ => P.openings
  sound := P.opening_valid

end
end CSIFish.Suite
