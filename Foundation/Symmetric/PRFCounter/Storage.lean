module

public import Foundation.Oracle.CounterStorage
public import Foundation.Symmetric.PRFCounter.Resource

/-!
# Bit storage bounds for counter encryption

Derive a polynomial bit bound at every intermediate time from the
source certificate. The table is an external oracle. All data returned
to the CPU and both locally retained traces are charged.
-/

@[expose] public section

namespace Foundation.Symmetric.PRFCounter.Resource
open CryptoOracle CounterMasking

/-- The same numeric bound works for either side and for every table. -/
def storageBound (S : Scheme) (time q : Nat → Nat) (caller : Interactive.Code) (n : Nat) : Nat :=
  let cap := n + q n + 3 + reductionTime S time n *
    (Interactive.EncodedStorage.addressCap caller + S.length n + 2)
  let codeBits := 3 + (Interactive.StructuredCodeStorage.codeEncoding.encode caller).length
  2 * codeBits + 1 + (296 * cap ^ 2 + 762 * cap + 393)

theorem storage_eq (S : Scheme) (time q : Nat → Nat) (caller : Interactive.Code)
    (n : Nat) (side : Bool) :
    storageBound S time q caller n =
      Storage.bound (compile side caller) (S.length n) (n + q n + 3) (reductionTime S time n) := by
  simp only [Storage.bound, Storage.compiled_length, Storage.increment, storageBound]
  rfl

theorem start_size (S : Scheme) (q : Nat → Nat) (n : Nat) :
    Storage.size (start S q n) ≤ n + q n + 3 := by
  apply (Storage.initial_size _ _).trans
  have h := capacityInput_length_le S q n
  simp only [Machine.encodeSecurityParameter, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-- A local statement about actual execution prefixes. This also holds
for incomplete runs up to the indicated horizon. -/
theorem compiled_peak (S : Scheme) (time q : Nat → Nat) (caller : Interactive.Code)
    (n : Nat) (side : Bool) (table : Fin (S.capacity n) → Bits (S.length n))
    (elapsed : Nat) (he : elapsed ≤ reductionTime S time n)
    (t : CounterMasking.Configuration)
    (ht : t ∈ (CounterMasking.eval (compile side caller) (Whole.bitOracle (padTable table))
      (start S q n) elapsed).support) :
    (Storage.completeEncoding.encode (compile side caller, t)).length ≤
      storageBound S time q caller n := by
  rw [storage_eq S time q caller n side]
  exact Storage.peak (compile side caller) (padTable table) (S.length n)
    (fun request => (padTable_length table request).le)
    (start S q n) _ (start_size S q n) _ _ he t ht

theorem storage_polynomial {S : Scheme} {time q : Nat → Nat} {caller : Interactive.Code}
    (W : SourceExecution S time q caller) : PolynomiallyBounded (storageBound S time q caller) := by
  have startBound := (PolynomiallyBounded.id.add W.queriesPoly).add (PolynomiallyBounded.const 3)
  have timeBound := Whole.budget_polynomial W.lengthPoly W.timePoly
  simpa only [← storage_eq S time q caller] using
    Storage.bound_polynomial (compile false caller) W.lengthPoly startBound
      (show PolynomiallyBounded (reductionTime S time) from timeBound)

/-- Preserve the existing target execution certificate and derive the
additional storage property without a new target-side hypothesis. -/
theorem compiled_with_storage {S : Scheme} {time q : Nat → Nat} {caller : Interactive.Code}
    (W : SourceExecution S time q caller) (side : Bool) :
    TargetExecution S (reductionTime S time) q (compile side caller) ∧
    PolynomiallyBounded (storageBound S time q caller) ∧
    ∀ n (table : Fin (S.capacity n) → Bits (S.length n)) elapsed,
      elapsed ≤ reductionTime S time n → ∀ t ∈
        (CounterMasking.eval (compile side caller) (Whole.bitOracle (padTable table))
          (start S q n) elapsed).support,
        (Storage.completeEncoding.encode (compile side caller, t)).length ≤
          storageBound S time q caller n :=
  ⟨compiled_execution S time q side caller W, storage_polynomial W,
    fun n table elapsed he t ht => compiled_peak S time q caller n side table elapsed he t ht⟩

theorem storageBound_le (S : Scheme) (time q : Nat → Nat) (caller : Interactive.Code) (n : Nat) :
    let addresses := Interactive.EncodedStorage.addressCap caller
    let cap := n + q n + 3 + reductionTime S time n * (addresses + S.length n + 2)
    storageBound S time q caller n ≤
      20 * addresses + 108 * caller.length + 296 * cap ^ 2 + 762 * cap + 402 := by
  have h := Interactive.StructuredCodeStorage.code_length caller
  dsimp only [storageBound]
  omega

/-- The charged code is the result of the registered compiler on the
source witness. This works for both branches of the binary reduction. -/
theorem transform_storage (S : Scheme) (time q : Nat → Nat) (side : Bool) (F A)
    (W : (sourceObject S time q).Witness F A) :
    let code := (transform S time q side).compiler.run W.code
    TargetExecution S (reductionTime S time) q code ∧
    TargetRealization S (reductionTime S time) q (fun n => reduce side 0 (A n)) code ∧
    PolynomiallyBounded (storageBound S time q W.code) ∧
    ∀ n (table : Fin (S.capacity n) → Bits (S.length n)) elapsed,
      elapsed ≤ reductionTime S time n → ∀ t ∈
        (CounterMasking.eval code (Whole.bitOracle (padTable table)) (start S q n) elapsed).support,
        (Storage.completeEncoding.encode (code, t)).length ≤ storageBound S time q W.code n := by
  have e : SourceExecution S time q W.code := W.executes
  obtain ⟨exec, poly, peak⟩ := compiled_with_storage e side
  exact ⟨exec, compiled_realization S time q side A W.code e W.realizes, poly, peak⟩

end Foundation.Symmetric.PRFCounter.Resource
