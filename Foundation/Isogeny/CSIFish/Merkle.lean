module

public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Position-bound Merkle openings for the CSI-FiSh public tuple

Addresses are root-to-leaf bit strings. Prefixes distinguish positions,
and separate constructors distinguish leaf and branch hash inputs. A pair
of inconsistent valid openings gives an explicit pair of colliding inputs.
-/

@[expose] public section

namespace CSIFish.Merkle

open scoped Classical

/-- Unambiguous node inputs including the node position. -/
inductive Node (X D : Type) where
  /-- Key curve at a leaf. -/
  | leaf (prefixBits : List Bool) (value : X)
  /-- Ordered children at an interior node. -/
  | branch (prefixBits : List Bool) (left right : D)

variable {X D : Type} (H : Node X D → D)

/-- Addresses and sibling vectors have exactly the specified length. -/
abbrev Address (d : Nat) := Fin d → Bool

/-- Restrict the leaf array to one child. -/
def child {d : Nat} (v : Address (d + 1) → X) (b : Bool) (a : Address d) : X :=
  v (Fin.cons b a)

/-- Root digest of the tree at a public prefix. -/
def root : {d : Nat} → List Bool → (Address d → X) → D
  | 0, p, v => H (.leaf p (v Fin.elim0))
  | _d + 1, p, v => H (.branch p (root (p ++ [false]) (child v false))
      (root (p ++ [true]) (child v true)))

/-- Sibling digests for a specified leaf, from the root downwards. -/
def proof : {d : Nat} → List Bool → (Address d → X) → Address d → Fin d → D
  | 0, _, _, _ => Fin.elim0
  | _d + 1, p, v, a =>
    Fin.cons (root H (p ++ [!a 0]) (child v (!a 0)))
      (proof (p ++ [a 0]) (child v (a 0)) (Fin.tail a))

/-- Insert the selected digest in its correct position. -/
def join (p : List Bool) (b : Bool) (selected other : D) : Node X D :=
  if b then .branch p other selected else .branch p selected other

/-- The root input computed from an alleged leaf and its sibling digests. -/
def input : {d : Nat} → List Bool → Address d → X → (Fin d → D) → Node X D
  | 0, p, _, x, _ => .leaf p x
  | _d + 1, p, a, x, s =>
    join p (a 0) (H (input (p ++ [a 0]) (Fin.tail a) x (Fin.tail s))) (s 0)

/-- Every honest path reconstructs the same root. -/
theorem correct {d : Nat} (p : List Bool) (v : Address d → X) (a : Address d) :
    H (input H p a (v a) (proof H p v a)) = root H p v := by
  induction d generalizing p with
  | zero =>
    have e : a = Fin.elim0 := Subsingleton.elim _ _
    rw [e, input, root]
  | succ d ih =>
    have e : v a = child v (a 0) (Fin.tail a) := by rw [child, Fin.cons_self_tail]
    rw [e, input, proof, Fin.tail_cons, Fin.cons_zero, ih, root]
    cases a 0 <;> rfl

/-- Collision in the public, position-bound hash function. -/
def Collision (z : Node X D × Node X D) : Prop := z.1 ≠ z.2 ∧ H z.1 = H z.2

/-- Descend through identical parents, stopping at the first differing
hash input or at the target leaf. -/
noncomputable def compare : {d : Nat} → List Bool → Address d → X → (Fin d → D) →
    X → (Fin d → D) → Node X D × Node X D
  | 0, p, _, x, _, y, _ => (.leaf p x, .leaf p y)
  | _d + 1, p, a, x, s, y, t =>
    let l := input H p a x s
    let r := input H p a y t
    if l = r then compare (p ++ [a 0]) (Fin.tail a) x (Fin.tail s) y (Fin.tail t)
    else (l, r)

private theorem selected_eq (p : List Bool) (b : Bool) {x y z w : D}
    (h : join (X := X) p b x z = join p b y w) : x = y := by
  cases b <;> simp_all [join]

/-- Binding reduces to a single hash collision, without any injectivity
assumption on digests. Both the address and tree depth are fixed. -/
theorem binding {d : Nat} (p : List Bool) (a : Address d) (x : X) (s : Fin d → D)
    (y : X) (t : Fin d → D) (ne : x ≠ y)
    (eq : H (input H p a x s) = H (input H p a y t)) :
    Collision H (compare H p a x s y t) := by
  induction d generalizing p with
  | zero =>
    rw [compare]
    exact ⟨fun h => ne (Node.leaf.inj h).2, eq⟩
  | succ d ih =>
    rw [compare]
    split
    · next h =>
      rw [input, input] at h
      exact ih _ _ _ _ (selected_eq _ _ h)
    · next h => exact ⟨h, eq⟩

end CSIFish.Merkle
