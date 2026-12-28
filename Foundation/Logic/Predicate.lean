module

public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Substitution and quantification of predicates

The predicate doctrine of types. Ordering is pointwise entailment. We use the posetal form of
adjunctions so substitution can also change universes. The bundled indexed category is in
`Logic.PredicateFunctor`.
-/

@[expose] public section

namespace Foundation.Logic

/-- A predicate on `X`, ordered by pointwise implication. -/
abbrev Pred (X : Type*) := X → Prop

namespace Pred

variable {X Y Z W : Type*}

/-- Inverse image along a substitution of parameters. -/
def pull (f : X → Y) : Pred Y →o Pred X :=
  ⟨fun Q x => Q (f x), fun _ _ h x => h (f x)⟩

theorem pull_id (P : Pred X) : pull id P = P := rfl

theorem pull_comp (f : X → Y) (g : Y → Z) (P : Pred Z) :
    pull (g ∘ f) P = pull f (pull g P) := rfl

/-- Implication internal to one fiber. -/
abbrev implies (P Q : Pred X) : Pred X := fun x => P x → Q x

theorem meet_implies (P Q R : Pred X) :
    P ⊓ Q ≤ R ↔ P ≤ implies Q R :=
  ⟨fun h x p q => h x ⟨p, q⟩, fun h x pq => h x pq.1 pq.2⟩

/-- Existential and universal quantification along any map. -/
def existsAlong (f : X → Y) (P : Pred X) : Pred Y :=
  fun y => ∃ x, f x = y ∧ P x

/-- Require `P` of every preimage under `f`. This holds vacuously on an empty fiber. -/
def forallAlong (f : X → Y) (P : Pred X) : Pred Y :=
  fun y => ∀ x, f x = y → P x

theorem exists_pull (f : X → Y) : GaloisConnection (existsAlong f) (pull f) := by
  intro P Q
  constructor
  · exact fun h x p => h (f x) ⟨x, rfl, p⟩
  · rintro h _ ⟨x, rfl, p⟩
    exact h x p

theorem pull_forall (f : X → Y) : GaloisConnection (pull f) (forallAlong f) := by
  intro Q P
  constructor
  · rintro h _ q x rfl
    exact h x q
  · exact fun h x q => h (f x) q x rfl

theorem frobenius (f : X → Y) (P : Pred X) (Q : Pred Y) :
    existsAlong f (P ⊓ pull f Q) = existsAlong f P ⊓ Q := by
  funext y
  apply propext
  constructor
  · rintro ⟨x, rfl, p, q⟩
    exact ⟨⟨x, rfl, p⟩, q⟩
  · rintro ⟨⟨x, rfl, p⟩, q⟩
    exact ⟨x, rfl, p, q⟩

/-- Beck–Chevalley needs only existence of lifts in the posetal doctrine.
In particular this applies to every pullback square of functions. -/
theorem baseChange (f : X → Y) (g : Z → Y) (u : W → X) (v : W → Z)
    (comm : ∀ w, f (u w) = g (v w))
    (lift : ∀ x z, f x = g z → ∃ w, u w = x ∧ v w = z) (P : Pred X) :
    pull g (existsAlong f P) = existsAlong v (pull u P) ∧
    pull g (forallAlong f P) = forallAlong v (pull u P) := by
  constructor <;> funext z <;> apply propext
  · constructor
    · rintro ⟨x, hx, p⟩
      obtain ⟨w, rfl, eq⟩ := lift x z hx
      exact ⟨w, eq, p⟩
    · rintro ⟨w, rfl, p⟩
      exact ⟨u w, comm w, p⟩
  · constructor
    · rintro h w rfl
      exact h (u w) (comm w)
    · intro h x hx
      obtain ⟨w, rfl, rfl⟩ := lift x z hx
      exact h w rfl

/-- Equality is the direct image of truth along the diagonal. -/
theorem diagonal (X : Type*) :
    existsAlong (fun x : X => (x, x)) ⊤ = fun p => p.1 = p.2 := by
  funext p
  apply propext
  constructor
  · rintro ⟨x, rfl, _⟩
    rfl
  · rcases p with ⟨x, y⟩
    intro h
    exact ⟨x, Prod.ext rfl h, trivial⟩

/-- A context extension can depend on the parameters. The computational
form avoids a cast along an equality of public instance families. -/
abbrev fiberAll (B : X → Type*) (P : ∀ x, Pred (B x)) : Pred X :=
  fun x => ∀ b, P x b

/-- Assert that the dependent fiber contains an element satisfying its predicate. -/
abbrev fiberExists (B : X → Type*) (P : ∀ x, Pred (B x)) : Pred X :=
  fun x => ∃ b, P x b

theorem fiberAll_eq (B : X → Type*) (P : ∀ x, Pred (B x)) :
    fiberAll B P = forallAlong (@Sigma.fst X B) (fun p => P p.1 p.2) := by
  funext x
  apply propext
  constructor
  · rintro h ⟨y, b⟩ rfl
    exact h b
  · exact fun h b => h ⟨x, b⟩ rfl

theorem fiberExists_eq (B : X → Type*) (P : ∀ x, Pred (B x)) :
    fiberExists B P = existsAlong (@Sigma.fst X B) (fun p => P p.1 p.2) := by
  funext x
  apply propext
  constructor
  · rintro ⟨b, p⟩
    exact ⟨⟨x, b⟩, rfl, p⟩
  · rintro ⟨⟨y, b⟩, rfl, p⟩
    exact ⟨b, p⟩

/-- Substitution for a guarded universal judgment. Both the guard and the
conclusion must be transported, in opposite directions. -/
theorem transport (f : X → Y) {D P : Pred X} {E Q : Pred Y}
    (guard : D ≤ pull f E) (post : pull f Q ≤ P) (h : E ≤ Q) : D ≤ P :=
  le_trans guard (le_trans ((pull f).monotone h) post)

/-- With two premises use conjunction in the fiber over the *same* input. -/
theorem transport₂ (f : X → Y) (g : X → Z) {D P : Pred X}
    {E Q : Pred Y} {G R : Pred Z}
    (left : D ≤ pull f E) (right : D ≤ pull g G)
    (post : pull f Q ⊓ pull g R ≤ P) (h : E ≤ Q) (k : G ≤ R) : D ≤ P :=
  le_trans (le_inf (le_trans left ((pull f).monotone h))
    (le_trans right ((pull g).monotone k))) post

end Pred
end Foundation.Logic
