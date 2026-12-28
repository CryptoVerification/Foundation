module

public import Mathlib.Logic.Relation

/-!
# Directed rewrites and reversible paths

Proof-relevant directed rewriting and its free reversible paths. All paths live in Type: two
rewrites with equal boundaries need not coincide. The later four-dimensional presentation
specifies which paths are identified.
-/

@[expose] public section

namespace Foundation.Logic.Polygraph

universe u v

/-- A directed sequence of elementary rewrites carrying the evidence for each step. -/
inductive RewritePath {A : Type u} (R : A → A → Type v) : A → A → Type (max u v) where
  /-- The empty rewrite path at `a`. -/
  | refl (a) : RewritePath R a a
  /-- Prefix a directed rewrite path with one step. -/
  | cons {a b c} : R a b → RewritePath R b c → RewritePath R a c

namespace RewritePath
variable {A : Type u} {R : A → A → Type v} {a b c : A}

/-- The path consisting of one rewrite step. -/
def single (s : R a b) : RewritePath R a b := .cons s (.refl b)

/-- The number of elementary rewrites in a directed path. -/
def length : {a b : A} → RewritePath R a b → Nat
  | _, _, .refl _ => 0
  | _, _, .cons _ p => 1 + length p

/-- Concatenate two directed paths with a common intermediate vertex. -/
def comp : {a b c : A} → RewritePath R a b → RewritePath R b c → RewritePath R a c
  | _, _, _, .refl _, q => q
  | _, _, _, .cons s p, q => .cons s (comp p q)

/-- Send a path through a vertex map that transports each elementary step. -/
def map {B : Type*} {S : B → B → Type*} (f : A → B)
    (h : ∀ {x y}, R x y → S (f x) (f y)) :
    {a b : A} → RewritePath R a b → RewritePath S (f a) (f b)
  | _, _, .refl _ => .refl _
  | _, _, .cons s p => .cons (h s) (p.map f h)

end RewritePath

/-- The raw free groupoid syntax of three-dimensional paths. -/
inductive Track {A : Type u} (R : A → A → Type v) : A → A → Type (max u v) where
  /-- The identity track at `a`. -/
  | refl (a) : Track R a a
  /-- View a single directed rewrite as a track. -/
  | step {a b} : R a b → Track R a b
  /-- Follow the first track and then the second. -/
  | comp {a b c} : Track R a b → Track R b c → Track R a c
  /-- Traverse a track in the reverse direction. -/
  | inv {a b} : Track R a b → Track R b a

namespace Track
variable {A : Type u} {R : A → A → Type v} {a b c : A}

/-- Regard a directed path as a track in the free reversible system. -/
def ofPath : {a b : A} → RewritePath R a b → Track R a b
  | _, _, .refl _ => .refl _
  | _, _, .cons s p => .comp (.step s) (ofPath p)

/-- Transport the reflexive track along equality of its endpoints. -/
def ofEq {a b : A} (h : a = b) : Track R a b := h ▸ .refl a

/-- Transport a track through a map on vertices and elementary rewrites, respecting inverses. -/
def map {B : Type*} {S : B → B → Type*} (f : A → B)
    (h : ∀ {x y}, R x y → S (f x) (f y)) :
    {a b : A} → Track R a b → Track S (f a) (f b)
  | _, _, .refl _ => .refl _
  | _, _, .step s => .step (h s)
  | _, _, .comp p q => .comp (map f h p) (map f h q)
  | _, _, .inv p => .inv (map f h p)

theorem map_id (path : Track R a b) :
    path.map (S := R) (fun x => x) (fun step => step) = path := by
  induction path <;> simp_all only [Track.map]

theorem map_map {B C : Type*} {S : B → B → Type*} {T : C → C → Type*}
    (f : A → B) (g : B → C)
    (first : ∀ {a b}, R a b → S (f a) (f b)) (second : ∀ {a b}, S a b → T (g a) (g b))
    {a b} (path : Track R a b) :
    (path.map f first).map g second = path.map (fun x => g (f x)) (fun step =>
      second (first step)) := by
  induction path <;> simp_all only [Track.map]

/-- Interpretation of paths requires a certificate for each actual rewrite. -/
theorem sound (h : ∀ {x y}, R x y → x = y) : {a b : A} → Track R a b → a = b
  | _, _, .refl _ => rfl
  | _, _, .step s => h s
  | _, _, .comp p q => (sound h p).trans (sound h q)
  | _, _, .inv p => (sound h p).symm

end Track
end Foundation.Logic.Polygraph
