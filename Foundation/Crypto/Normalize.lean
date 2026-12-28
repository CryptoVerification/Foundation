module

public import Foundation.Crypto.Proof

/-!
# Normalization of executable plans

Normalize typed compiler chains without interpreting security, choosing a machine or changing
the order and multiplicity of emitted programs.
-/

@[expose] public section

namespace Crypto

universe a b p

/-- A sequential list whose intermediate machine types must agree. -/
inductive CompilerChain (K : CodeSystem) : K.Machine → K.Machine → Type where
  /-- The empty chain leaves a program on machine `m` unchanged. -/
  | nil (m) : CompilerChain K m m
  /-- Execute the given primitive before the remaining chain. -/
  | cons {m n k} : K.Primitive m n → CompilerChain K n k → CompilerChain K m k

namespace CompilerChain

variable {K : CodeSystem}

/-- Concatenate two typed compiler chains at their common machine. -/
def append {m n k} : CompilerChain K m n → CompilerChain K n k → CompilerChain K m k
  | .nil _, second => second
  | .cons p tail, second => .cons p (tail.append second)

/-- Execute the primitives in order on the supplied code. -/
def run {m n} : CompilerChain K m n → K.Code m → K.Code n
  | .nil _, code => code
  | .cons p tail, code => tail.run (K.runPrimitive p code)

/-- Count the primitive compiler steps in a chain. -/
def length {m n} : CompilerChain K m n → Nat
  | .nil _ => 0
  | .cons _ tail => tail.length + 1

/-- Single primitives have no extra terminal identity; longer chains are
right associated and contain no identity composition nodes. -/
def toCompiler {m n} : CompilerChain K m n → Compiler K m n
  | .nil m => .identity m
  | .cons p (.nil _) => .primitive p
  | .cons p (.cons q tail) => .comp (.primitive p) (toCompiler (.cons q tail))

theorem run_append {m n k} (first : CompilerChain K m n) (second : CompilerChain K n k)
    (code : K.Code m) : (first.append second).run code = second.run (first.run code) := by
  induction first with
  | nil m => rfl
  | cons p tail ih => exact ih second (K.runPrimitive p code)

@[simp] theorem append_nil {m n} (chain : CompilerChain K m n) :
    chain.append (.nil n) = chain := by
  induction chain with
  | nil m => rfl
  | cons p tail ih => exact congrArg (cons p) ih

theorem append_assoc {m n k l} (first : CompilerChain K m n)
    (second : CompilerChain K n k) (third : CompilerChain K k l) :
    (first.append second).append third = first.append (second.append third) := by
  induction first with
  | nil m => rfl
  | cons p tail ih => exact congrArg (cons p) (ih second)

theorem run_toCompiler {m n} (chain : CompilerChain K m n) (code : K.Code m) :
    chain.toCompiler.run code = chain.run code := by
  induction chain with
  | nil m => rfl
  | cons p tail ih =>
      cases tail with
      | nil n => rfl
      | cons q rest => exact ih (K.runPrimitive p code)

end CompilerChain

namespace Compiler

variable {K : CodeSystem}

/-- Flatten a compiler into its list of typed primitive steps, erasing identities. -/
def chain {m n} : Compiler K m n → CompilerChain K m n
  | .identity m => .nil m
  | .primitive p => .cons p (.nil _)
  | .comp first second => first.chain.append second.chain

theorem chain_run {m n} (compiler : Compiler K m n) (code : K.Code m) :
    compiler.chain.run code = compiler.run code := by
  induction compiler with
  | identity m => rfl
  | primitive p => rfl
  | comp first second hf hs =>
      rw [chain, CompilerChain.run_append, hf, hs]
      rfl

@[simp] theorem chain_toCompiler {m n} (path : CompilerChain K m n) :
    path.toCompiler.chain = path := by
  induction path with
  | nil m => rfl
  | cons p tail ih =>
      cases tail with
      | nil n => rfl
      | cons q rest =>
          change (CompilerChain.cons p (.nil _)).append
            (CompilerChain.cons q rest).toCompiler.chain = _
          rw [ih]
          rfl

/-- Rebuild a compiler from its flattened chain of primitives. -/
def normalize {m n} (compiler : Compiler K m n) : Compiler K m n := compiler.chain.toCompiler

@[simp] theorem normalize_run {m n} (compiler : Compiler K m n) (code : K.Code m) :
    compiler.normalize.run code = compiler.run code := by
  rw [normalize, CompilerChain.run_toCompiler, chain_run]

/-- A fixed point after one pass, as syntax, not just as execution behavior. -/
@[simp] theorem normalize_idempotent {m n} (compiler : Compiler K m n) :
    compiler.normalize.normalize = compiler.normalize := by
  simp only [normalize, chain_toCompiler]

@[simp] theorem normalize_comp_identity {m n} (compiler : Compiler K m n) :
    (compiler.comp (.identity n)).normalize = compiler.normalize := by
  simp only [normalize, chain, CompilerChain.append_nil]

@[simp] theorem normalize_identity_comp {m n} (compiler : Compiler K m n) :
    ((Compiler.identity m).comp compiler).normalize = compiler.normalize := rfl

theorem normalize_comp_assoc {m n k l} (first : Compiler K m n)
    (second : Compiler K n k) (third : Compiler K k l) :
    ((first.comp second).comp third).normalize = (first.comp (second.comp third)).normalize := by
  simp only [normalize, chain, CompilerChain.append_assoc]

end Compiler

namespace Plan

variable {K : CodeSystem} {n k : Nat}
  {M : Fin n → K.Machine} {N : Fin k → K.Machine} {m : K.Machine}

/-- Normalize the entire compiler chain from the conclusion to each
hypothesis occurrence. This also removes identities across rule boundaries. -/
def normalizePaths (ps : List (Path K n m)) : List (Path K n m) :=
  ps.map fun (i, ⟨t, c⟩) => (i, ⟨t, c.normalize⟩)

@[simp] theorem normalizePaths_idempotent (ps : List (Path K n m)) :
    normalizePaths (normalizePaths ps) = normalizePaths ps := by
  simp only [normalizePaths, List.map_map, Function.comp_def, Compiler.normalize_idempotent]

/-- Execute a normalized compiler for each path and retain its hypothesis index. -/
def runNormalized (p : Plan K M m) (code : K.Code m) : List (Output K n) :=
  (normalizePaths p.paths).map fun (i, ⟨t, c⟩) => (i, ⟨t, c.run code⟩)

theorem runNormalized_eq (p : Plan K M m) (code : K.Code m) :
    p.runNormalized code = p.run code := by
  rw [runNormalized, normalizePaths, ← p.paths_run code, List.map_map]
  apply List.map_congr_left
  rintro ⟨i, t, c⟩ _
  simp only [Function.comp_apply, Compiler.normalize_run]

theorem runNormalized_substitute (p : Plan K M m) (r : ∀ i, Plan K N (M i)) (code : K.Code m) :
    (p.substitute r).runNormalized code = p.runWith r code := by
  rw [runNormalized_eq, run_substitute]

end Plan

variable {K : CodeSystem} {L : Language.{a, b} K} {P : Params.{a, b, p} L}
  {Γ : Context P} {X : L.Object} {F : P.Family X}

/-- Run the proof after normalizing the compiler along each branch. -/
def Proof.runNormalized (d : Crypto.Proof Γ X F) (code : K.Code (L.machine X)) :
    List (Nat × Sigma K.Code) :=
  ((Proof.plan d).runNormalized code).map (fun (i, packed) => (i.val, packed))

theorem Proof.runNormalized_eq (d : Crypto.Proof Γ X F)
    (code : K.Code (L.machine X)) : runNormalized d code = run d code := by
  rw [runNormalized, Plan.runNormalized_eq]
  rfl

end Crypto
