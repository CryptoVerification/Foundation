module

public import Foundation.Isogeny.CSIDH.Action
public import Foundation.Probability.Events
public import Foundation.Crypto.Semantics.Probability.ObserverBound

/-!
# Passive non-interactive key exchange

The independent challenge is a uniformly sampled valid coefficient. The real
challenge is the result of decoding and walking from the honest second public key.
-/

@[expose] public section

namespace CSIDH

open Foundation.Probability
open scoped ENNReal
noncomputable section

variable {d : ℕ} {G X A : Type} [CommGroup G] [MulAction G X]

/-- The bijection used for a simply transitive action. -/
def orbit (G : Type) [CommGroup G] [MulAction G X] (x : X) : G → X := (· • x)

/-- Private sampling followed by reduction modulo principal ideals. -/
def classes (P : Action G X d) (m : ℕ) : PMF G :=
  (uniform (Secret d m)).map (classOf P.prime)

/-- A single public curve from a class distribution. -/
def publicLaw (x : X) (μ : PMF G) := μ.map (orbit G x)

/-- The three curves in the group-action decision problem. -/
abbrev Triple (X : Type) := X × X × X

/-- The observation keeps rejection explicit. -/
abbrev View (A : Type) := A × A × Option A

/-- Display curves as coefficients, with a successful challenge. -/
def present (C : Codec X A) (v : Triple X) : View A :=
  (C.encode v.1, C.encode v.2.1, some (C.encode v.2.2))

variable [Fintype G]

/-- Group-action DDH with arbitrary class distributions. The third element is
either the action of the product or an independent uniform orbit point. -/
def triples (x : X) (μ ν : PMF G) (real : Bool) : PMF (Triple X) :=
  μ.bind fun a => ν.bind fun b =>
    if real then PMF.pure (a • x, b • x, (a * b) • x)
    else (publicLaw x (uniform G)).map fun y => (a • x, b • x, y)

/-- Standard uniform group-action DDH advantage. -/
def ddh (G : Type) [CommGroup G] [MulAction G X] [Fintype G]
    (x : X) (D : Triple X → PMF Bool) :=
  observerGap (triples x (uniform G) (uniform G) true)
    (triples x (uniform G) (uniform G) false) D

variable (P : Action G X d) (C : Codec X A)

/-- Passive test on two honest keys and either their secret or a random orbit point. -/
def game (m : ℕ) (real : Bool) : PMF (View A) :=
  (uniform (Secret d m)).bind fun a => (uniform (Secret d m)).bind fun b =>
    let pk := C.encode (P.key a)
    let peer := C.encode (P.key b)
    if real then PMF.pure (pk, peer, derive P C a peer)
    else (publicLaw P.base (uniform G)).map fun y => (pk, peer, some (C.encode y))

/-- Passive distinguishing advantage. -/
def advantage (m : ℕ) (D : View A → PMF Bool) :=
  observerGap (game P C m true) (game P C m false) D

/-- Translate the decision problem to the coefficient interface. -/
def observe (C : Codec X A) (D : View A → PMF Bool) : Triple X → PMF Bool := D ∘ present C

theorem game_eq (m : ℕ) (r : Bool) :
    game P C m r =
      (triples P.base (classes P m) (classes P m) r).map (present C) := by
  cases r <;>
    simp only [game, derive, C.complete, Option.map_some, Bool.false_eq_true, ↓reduceIte,
      Action.key, Action.walk_eq, triples, classes, PMF.map_bind, PMF.bind_map, PMF.pure_map,
      PMF.map_comp, Function.comp_def, present, mul_smul]

/-- The short-vector assumption has an exact, lossless protocol reduction. -/
theorem advantage_eq (m : ℕ) (D : View A → PMF Bool) :
    advantage P C m D =
      observerGap (triples P.base (classes P m) (classes P m) true)
        (triples P.base (classes P m) (classes P m) false) (observe C D) := by
  simp only [advantage, observerGap, game_eq, PMF.bind_map, observe]

/-- Simple transitivity suffices for a uniform orbit point to be a uniform curve. -/
theorem uniform_curve [Fintype X] [Nonempty X] (x : X)
    (h : Function.Bijective (orbit G x)) :
    publicLaw x (uniform G) = uniform X :=
  uniform_map_equiv (Equiv.ofBijective (orbit G x) h)

end
end CSIDH
