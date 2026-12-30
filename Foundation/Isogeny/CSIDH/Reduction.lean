module

public import Foundation.Isogeny.CSIDH.Game
public import Foundation.Crypto.Semantics.Probability.FiniteObserverVariation

/-!
# From short vectors to uniform group-action DDH

A single public curve is sufficient for each of the four distribution switches.
The other party is sampled locally. No inverse to the orbit map is used.
-/

@[expose] public section

namespace CSIDH

open Foundation.Probability
open scoped ENNReal
noncomputable section

variable {d : ℕ} {G X A : Type} [CommGroup G] [MulAction G X] [Fintype G]

/-- Given the first public curve, simulate the second party and challenge. -/
def left (x : X) (ν : PMF G) (r : Bool) (u : X) : PMF (Triple X) :=
  ν.bind fun b =>
    if r then PMF.pure (u, b • x, b • u)
    else (publicLaw x (uniform G)).map fun y => (u, b • x, y)

/-- Given the second public curve, simulate the first party and challenge. -/
def right (x : X) (μ : PMF G) (r : Bool) (v : X) : PMF (Triple X) :=
  μ.bind fun a =>
    if r then PMF.pure (a • x, v, a • v)
    else (publicLaw x (uniform G)).map fun y => (a • x, v, y)

theorem via_left (x : X) (μ ν : PMF G) (r : Bool) :
    triples x μ ν r = (publicLaw x μ).bind (left x ν r) := by
  simp only [triples, publicLaw, PMF.bind_map, Function.comp_def, orbit, left, ← mul_smul]
  exact congrArg (PMF.bind μ) (funext fun a =>
    congrArg (PMF.bind ν) (funext fun b => by rw [mul_comm a b]))

theorem via_right (x : X) (μ ν : PMF G) (r : Bool) :
    triples x μ ν r = (publicLaw x ν).bind (right x μ r) := by
  unfold triples publicLaw
  rw [PMF.bind_comm μ, PMF.bind_map]
  simp only [Function.comp_def, orbit, right, mul_smul, publicLaw]

private theorem gap {T : Type} (a b c : PMF T) (D : T → PMF Bool) :
    observerGap a c D ≤ observerGap a b D + observerGap b c D :=
  probabilityGap.triangle _ _ _

theorem switch (x : X) (μ ν : PMF G) (r : Bool) (D : Triple X → PMF Bool) :
    observerGap (triples x μ μ r) (triples x ν ν r) D ≤
      observerGap (publicLaw x μ) (publicLaw x ν) (fun u => (left x μ r u).bind D) +
      observerGap (publicLaw x μ) (publicLaw x ν) (fun v => (right x ν r v).bind D) := by
  apply (gap _ (triples x ν μ r) _ D).trans
  apply add_le_add
  · rw [via_left, via_left x ν, observerGap_bind]
  · rw [via_right, via_right x ν ν, observerGap_bind]

variable (P : Action G X d) (C : Codec X A) (m : ℕ) (D : View A → PMF Bool)

/-- The four one-curve tests produced by the reduction. -/
def probe (first r : Bool) (u : X) : PMF Bool :=
  (if first then left P.base (classes P m) r u
    else right P.base (uniform G) r u).bind (observe C D)

/-- The distribution error for one short-vector public key. -/
def bias (F : X → PMF Bool) :=
  observerGap (publicLaw P.base (classes P m)) (publicLaw P.base (uniform G)) F

/-- Quantitative reduction for a fixed distinguisher. The DDH and public-key tests
are explicit so that an efficiency proof can be supplied for just these tests. -/
theorem bound {ε δ : ℝ≥0∞} (decision : ddh G P.base (observe C D) ≤ ε)
    (sampling : ∀ first r, bias P m (probe P C m D first r) ≤ δ) :
    advantage P C m D ≤ (δ + δ) + (ε + (δ + δ)) := by
  let T := observe C D
  let S := triples P.base (classes P m) (classes P m)
  let U := triples P.base (uniform G) (uniform G)
  have h (r) : observerGap (S r) (U r) T ≤ δ + δ :=
    (switch P.base (classes P m) (uniform G) r T).trans
      (add_le_add (sampling true r) (sampling false r))
  rw [advantage_eq]
  apply (gap (S true) (U true) (S false) T).trans
  apply add_le_add (h true)
  apply (gap (U true) (U false) (S false) T).trans
  apply add_le_add decision
  rw [observerGap, probabilityGap.comm]
  exact h false

/-- Unconditional statistical version of the four sampler terms. It only requires
the variation of public curves, so distinct exponent vectors may coincide. -/
theorem variation [Fintype X] :
    let δ := ENNReal.ofReal (finiteVariation
      (publicLaw P.base (classes P m)) (publicLaw P.base (uniform G)))
    advantage P C m D ≤ (δ + δ) + (ddh G P.base (observe C D) + (δ + δ)) :=
  bound P C m D le_rfl fun _ _ => all_observers_bound _ _ _ trivial

end
end CSIDH
