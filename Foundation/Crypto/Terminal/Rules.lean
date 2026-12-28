module

public import Foundation.Crypto.Compile

/-!
# Rules with finitely many premises

Executable proof syntax with finite lists of premises, including the empty list. A premise
always has a typed compiler. A rule with no premises makes no reduction requests. Its
justification lives in the interpretation.
-/

@[expose] public section

namespace Crypto.Terminal

open CategoryTheory
universe j r s a b p u v

/-- Concatenate in positional order, retaining repeated occurrences. -/
def collect {n : Nat} {α : Type u} (xs : Fin n → List α) : List α := (List.ofFn xs).flatten

theorem collect_map {n : Nat} {α : Type u} {β : Type v} (xs : Fin n → List α) (f : α → β) :
    (collect xs).map f = collect (fun i => (xs i).map f) := by
  simp only [collect, List.map_flatten, List.map_ofFn, Function.comp_def]

theorem collect_flatMap {n : Nat} {α : Type u} {β : Type v}
    (xs : Fin n → List α) (f : α → List β) :
    (collect xs).flatMap f = collect (fun i => (xs i).flatMap f) := by
  simp only [collect, List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_ofFn,
    Function.comp_def]

theorem collect_zero {α : Type u} (xs : Fin 0 → List α) : collect xs = [] := by
  simp [collect]

theorem collect_succ {α : Type u} {n : Nat} (xs : Fin (n + 1) → List α) :
    collect xs = xs 0 ++ collect (fun i => xs i.succ) := by
  rw [collect, List.ofFn_succ, List.flatten_cons]
  rfl

/-- A finite-arity rule system with a typed compiler from each conclusion to each premise. -/
structure Rules (K : CodeSystem) {J : Type j} (machine : J → K.Machine) where
  /-- Labels of rules, including those with no premises. -/
  Name : Type r
  /-- The number of ordered premises for each rule. -/
  arity : Name → Nat
  /-- The judgment at a specified position in the rule's input context. -/
  premise : (r : Name) → Fin (arity r) → J
  /-- The judgment proved by the rule. -/
  conclusion : Name → J
  /-- Transform code at the conclusion into code for the chosen premise. -/
  compiler : ∀ r i, Compiler K (machine (conclusion r)) (machine (premise r i))

namespace Rules

variable {K : CodeSystem} {J : Type j} {m : J → K.Machine}
  (R : Rules.{j, r} K m)

/-- Forget the compilers to obtain a presentation of the underlying inference rules. -/
abbrev syntaxOf : Foundation.Logic.Presentation where
  Judgment := J
  Rule := R.Name
  arity := R.arity
  premise := R.premise
  conclusion := R.conclusion

/-- An ordered context of judgments for this rule system. -/
abbrev Ctx := Foundation.Logic.Context R.syntaxOf

/-- A derivation of `a` from the hypotheses in `Γ`, allowing rules with no premises. -/
abbrev Proof (Γ : R.Ctx) (a : J) := Foundation.Logic.Derivation R.syntaxOf Γ a

/-- Output code whose type is fixed by the receiving hypothesis. -/
abbrev Code (Γ : R.Ctx) := Σ i : Fin Γ.length, K.Code (m (Γ.claim i))

/-- The original inference rules and extra rules can coexist. -/
def extend (S : Rules.{j, s} K m) : Rules K m where
  Name := R.Name ⊕ S.Name
  arity := Sum.elim R.arity S.arity
  premise := fun n => match n with | .inl r => R.premise r | .inr s => S.premise s
  conclusion := Sum.elim R.conclusion S.conclusion
  compiler := fun n => match n with | .inl r => R.compiler r | .inr s => S.compiler s

/-- Translate proofs into the extended system by retaining the rules of the first summand. -/
def inclusion (S : Rules.{j, s} K m) :
    Foundation.Logic.Translation R.syntaxOf (R.extend S).syntaxOf where
  judgment := id
  rule r := Foundation.Logic.Derivation.apply (T := (R.extend S).syntaxOf)
    (Γ := (R.syntaxOf.ruleContext r).map (U := (R.extend S).syntaxOf) id)
    (Sum.inl r) fun i => Foundation.Logic.Derivation.hypothesis
      (T := (R.extend S).syntaxOf)
      (Γ := (R.syntaxOf.ruleContext r).map (U := (R.extend S).syntaxOf) id) i

/-- A system with a single nullary rule concluding `a`. -/
def fact (K : CodeSystem) (m : J → K.Machine) (a : J) : Rules K m where
  Name := Unit
  arity _ := 0
  premise _ := Fin.elim0
  conclusion _ := a
  compiler _ i := Fin.elim0 i

variable {R} {Γ Δ : R.Ctx} {a : J}

/-- Prove the conclusion of a nullary rule in any context. -/
def close (R : Rules K m) (r : R.Name) (h : R.arity r = 0) {Γ : R.Ctx} :
    R.Proof Γ (R.conclusion r) :=
  Foundation.Logic.Derivation.cutRule (T := R.syntaxOf) (Γ := Γ) r
    (fun i => (Nat.not_lt_zero i.val (h ▸ i.isLt)).elim)

/-- Run the branches of a proof in premise order and emit code at its hypothesis leaves. -/
def emit : {a : J} → R.Proof Γ a → K.Code (m a) → List (R.Code Γ)
  | _, .hypothesis i, code => [⟨i, code⟩]
  | _, .apply r children, code =>
    collect fun i => emit (children i) ((R.compiler r i).run code)

/-- Return the emitted code with each hypothesis position represented by a natural number. -/
def run (d : R.Proof Γ a) (code : K.Code (m a)) : List (Nat × Sigma K.Code) :=
  (emit d code).map fun x => (x.1.val, ⟨_, x.2⟩)

theorem emit_close (R : Rules K m) (r : R.Name) (h : R.arity r = 0)
    {Γ : R.Ctx} (code : K.Code (m (R.conclusion r))) :
    emit (R.close r h (Γ := Γ)) code = [] := by
  rw [close, Foundation.Logic.Derivation.cutRule_eq, emit]
  have empty {n : Nat} (xs : Fin n → List (R.Code Γ)) (hn : n = 0) : collect xs = [] := by
    subst n
    exact collect_zero xs
  exact empty _ h

theorem emit_substitute (d : R.Proof Γ a) (f : ∀ i, R.Proof Δ (Γ.claim i))
    (code : K.Code (m a)) :
    emit (d.substitute f) code = (emit d code).flatMap fun x => emit (f x.1) x.2 := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun a d => ∀ p : K.Code (m a),
      emit (d.substitute f) p = (emit d p).flatMap (fun x => emit (f x.1) x.2))
    (fun i p => by simp [emit]) (fun r children ih p => ?_) d code
  rw [Foundation.Logic.Derivation.substitute_apply, emit, emit, collect_flatMap]
  exact congrArg collect (funext fun i => ih i _)

theorem emit_inclusion (S : Rules.{j, s} K m) (d : R.Proof Γ a) (code : K.Code (m a)) :
    emit ((R.inclusion S).translate d) code = emit d code := by
  refine Foundation.Logic.Derivation.rec
    (motive := fun a d => ∀ p : K.Code (m a),
      emit ((R.inclusion S).translate d) p = emit d p)
    (fun _ _ => rfl) (fun r children ih p => ?_) d code
  change collect (fun i => emit ((R.inclusion S).translate (children i))
    ((R.compiler r i).run p)) = _
  rw [emit]
  exact congrArg collect (funext fun i => ih i _)

/-- Zero outputs are the empty list in the Kleisli category. Cut is ordered
substitution, without inserting a dummy assumption. -/
def programs (R : Rules K m) : (R.Ctx)ᵒᵖ ⥤ KleisliCat List where
  obj Γ := KleisliCat.mk List (R.Code Γ.unop)
  map f := fun x => emit (f.unop.forest x.1) x.2
  map_id _ := rfl
  map_comp f g := by
    funext x
    change emit (Foundation.Logic.Polygraph.Cell.forest (g.unop ≫ f.unop) x.1) x.2 = _
    rw [Foundation.Logic.Context.forest_comp]
    exact emit_substitute _ _ _

end Rules

section Ordinary

variable {K : CodeSystem} {L : Language.{a, b} K} {P : Params.{a, b, p} L}

/-- The machine on which the code of the given claim runs. -/
abbrev machine (P : Params L) (a : Claim P) := L.machine a.object

/-- Regard the unary and binary rules of a cryptographic language as finite-arity rules. -/
abbrev ordinary (P : Params L) : Rules K (machine P) where
  Name := Crypto.Rule P
  arity := (presentation P).arity
  premise := (presentation P).premise
  conclusion := (presentation P).conclusion
  compiler := fun r => match r with
    | .transport e _ => fun _ => e.compiler
    | .binary e _ => Fin.cases (L.binaryCompilers e).1 (fun _ => (L.binaryCompilers e).2)

/-- Compiling just the original rules yields the original programs. -/
theorem ordinary_run {Γ : Crypto.Context P} {X F} (d : Crypto.Proof Γ X F)
    (code : K.Code (L.machine X)) :
    Rules.run (R := ordinary P) d code = Crypto.Proof.run d code := by
  suffices h : ∀ {a : Claim P} (t : (ordinary P).Proof Γ a) (p : K.Code (machine P a)),
      Rules.emit (R := ordinary P) t p =
        (Crypto.Proof.plan (P := P) t).emit p by
    rw [Rules.run, h, Crypto.Proof.run, ← Plan.emit_run, List.map_map]
    rfl
  intro a t p
  refine Foundation.Logic.Derivation.rec
    (motive := fun a t => ∀ p : K.Code (machine P a),
      Rules.emit (R := ordinary P) t p = (Crypto.Proof.plan (P := P) t).emit p)
    (fun _ _ => rfl) (fun r children ih p => ?_) t p
  cases r with
  | transport e F =>
    rw [Rules.emit, collect_succ, collect_zero, List.append_nil]
    exact ih 0 _
  | binary e F =>
    rw [Rules.emit, collect_succ, collect_succ, collect_zero, List.append_nil]
    exact congrArg₂ (· ++ ·) (ih 0 _) (ih 1 _)

end Ordinary
end Crypto.Terminal
