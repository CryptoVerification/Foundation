module

public import Foundation.Crypto.Semantics.Probability.FiniteFunction
public import Foundation.Oracle.ContextualTransform
public import Foundation.Symmetric.PRFCounter.Basic

/-!
# The ideal context for counter encryption

Perfect ideal privacy from fresh counter inputs to a single random
function table. Resampling is an analysis identity, never a machine operation.
-/

@[expose] public section

namespace Foundation.Symmetric.PRFCounter
open Foundation.Probability CryptoOracle
open scoped ENNReal
set_option maxHeartbeats 1000000

/-- A single random-function entry can be independently refreshed without
changing the uniform table distribution. -/
theorem uniform_resample {capacity length : Nat} (index : Fin capacity) :
    (uniform (Fin capacity → Bits length)).bind (fun table =>
      (uniform (Bits length)).map (fun pad => Function.update table index pad)) =
    uniform (Fin capacity → Bits length) :=
  uniform_function_resample index

noncomputable def freshOracle (capacity length : Nat) :
    Oracle (Request length) (Response length) Nat :=
  fun counter _ => if counter < capacity then
    (uniform (Bits length)).map (fun ciphertext =>
      (counter + 1, some (counter, ciphertext)))
  else PMF.pure (counter, none)

private theorem uniform_xor_bind {length : Nat} {Result : Type} (message : Bits length)
    (f : Bits length → ProbComp Result) :
    (uniform (Bits length)).bind (fun pad => f (Bits.xor pad message)) =
      (uniform (Bits length)).bind f := by
  have h := congrArg (fun p : ProbComp (Bits length) => p.bind f) (Bits.uniform_xor message)
  simpa only [PMF.bind_map, Function.comp_def, Bits.xor_comm] using h

namespace Adaptive

open CryptoOracle.ContextualTransform

abbrev Table (capacity length : Nat) := Fin capacity → Bits length
abbrev Hidden (capacity length : Nat) := Table capacity length × Nat

variable {capacity length : Nat}

/-- Keep the originally sampled table in the state. -/
noncomputable def kept (capacity length : Nat) (side : Bool) :
    Oracle (Request length) (Response length) (Hidden capacity length) :=
  fun s request => (oracle s.1 side s.2 request).map fun z => ((s.1, z.1), z.2)

noncomputable def prior (counter : Nat) (edit : Table capacity length → Table capacity length) :
    PMF (Hidden capacity length) :=
  (uniform (Table capacity length)).map fun t => (edit t, counter)

/-- Conditioning on previous responses may change the used prefix. The
entire unused suffix must still be the corresponding part of a uniform table. -/
def invariant (_ : Nat) (μ : PMF (Hidden capacity length)) (ν : PMF Nat) : Prop :=
  ∃ counter edit, (∀ t i, counter ≤ i.val → edit t i = t i) ∧
    μ = prior counter edit ∧ ν = PMF.pure counter

theorem round (side : Bool) (n : Nat) (μ : PMF (Hidden capacity length)) (ν : PMF Nat)
    (h : invariant n μ ν) (request : Request length) :
    Nonempty (Round (invariant n)
      (μ.bind fun x => kept capacity length side x request)
      (ν.bind fun y => freshOracle capacity length y request)) := by
  classical
  obtain ⟨counter, edit, fresh, rfl, rfl⟩ := h
  by_cases hc : counter < capacity
  · let index : Fin capacity := ⟨counter, hc⟩
    let message := selected side request
    let updated := fun (pad : Bits length) (t : Table capacity length) =>
      edit (Function.update t index pad)
    let response : Bits length → Response length := fun pad =>
      some (counter, Bits.xor pad message)
    refine ⟨⟨(uniform (Bits length)).map (fun pad =>
      (response pad, prior (counter + 1) (updated pad), PMF.pure (counter + 1))), ?_, ?_, ?_⟩⟩
    · unfold prior
      conv =>
        lhs
        rw [← uniform_resample index]
      simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def, kept, oracle, hc,
        dite_true, PMF.pure_map, PMF.map_comp, encrypt]
      rw [PMF.bind_comm]
      have current (t) : edit t ⟨counter, hc⟩ = t ⟨counter, hc⟩ := fresh t _ (le_refl _)
      simp only [index, updated, response, message, current, Function.update_self]
      rfl
    · simp only [PMF.pure_bind, freshOracle, hc, if_true, PMF.bind_map,
        Function.comp_def, PMF.pure_map, response]
      exact (uniform_xor_bind message (fun c => PMF.pure (counter + 1, some (counter, c)))).symm
    · intro z hz
      obtain ⟨pad, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      refine ⟨counter + 1, updated pad, ?_, rfl, rfl⟩
      intro t i hi
      have ne : i ≠ index := fun e => by subst i; simp [index] at hi
      exact (fresh _ i (by omega)).trans (Function.update_of_ne ne _ _)
  · refine ⟨⟨PMF.pure (none, prior counter edit, PMF.pure counter), ?_, ?_, ?_⟩⟩
    · simp only [prior, PMF.pure_bind, PMF.map_comp, Function.comp_def, PMF.bind_map,
        kept, oracle, hc, dite_false, PMF.pure_map]
      rfl
    · simp [freshOracle, hc, PMF.pure_map]
    · intro z hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨counter, edit, fresh, rfl, rfl⟩

/-- The index permits every call. Exhaustion is part of the response law. -/
noncomputable def contract (capacity length : Nat) (side : Bool) :
    Contract (kept capacity length side) (freshOracle capacity length) some
      (fun x y => x.2 = y) where
  invariant := invariant
  stop := by
    intro n μ ν h
    obtain ⟨counter, edit, _, rfl, rfl⟩ := h
    apply (RelLift.map_eq_iff Prod.snd id).mpr
    simp [prior, PMF.map_comp, Function.comp_def, PMF.pure_map]
    exact PMF.map_const _ _
  step := by
    rintro n m h μ ν hInv r
    cases Option.some.inj h
    exact round side n μ ν hInv r

def project {B : Type} (x : Outcome (Request length) (Response length) B (Hidden capacity length)) :
    Outcome (Request length) (Response length) B Nat := ⟨x.result, x.state.2, x.trace⟩

theorem run_kept {B : Type} (side : Bool) (table : Table capacity length) (counter : Nat)
    (p : Program (Request length) (Response length) B) :
    (p.run (kept capacity length side) (table, counter)).map project =
      p.run (oracle table side) counter := by
  induction p generalizing counter with
  | done => simp [Program.run, project, PMF.pure_map]
  | coin k ih => simp only [Program.run, PMF.map_bind, ih]
  | query request k ih =>
    simp only [Program.run, kept, PMF.map_bind, PMF.bind_map, Function.comp_def]
    congr 1
    funext z
    rw [← ih z.2 z.1]
    simp only [PMF.map_comp, Function.comp_def, project]

/-- The complete typed public law agrees, including adaptive requests,
responses, the returned value, and the final counter. -/
theorem full_law {B : Type} (capacity : Nat) (side : Bool) (counter : Nat)
    (p : Program (Request length) (Response length) B) :
    (uniform (Table capacity length)).bind (fun t => p.run (oracle t side) counter) =
      p.run (freshOracle capacity length) counter := by
  have start : (contract capacity length side).invariant 0
      (prior counter id) (PMF.pure counter) :=
    ⟨counter, id, fun _ _ _ => rfl, rfl, rfl⟩
  have exactView := (contract capacity length side).observe start (allows_all p 0)
    project id (fun x y h => by
      rcases x with ⟨a, ⟨t, i⟩, l⟩
      rcases y with ⟨b, j, r⟩
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl)
  simpa only [runFrom, prior, PMF.pure_bind, PMF.map_id, PMF.bind_map, Function.comp_def,
    PMF.map_bind, id_eq, run_kept] using ContextualEquivalence.iff_map.mp exactView

end Adaptive
end Foundation.Symmetric.PRFCounter
