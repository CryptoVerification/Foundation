module

public import Foundation.Hash.StructuredHashStorage
public import Foundation.Oracle.StructuredPrivateStorage

/-!
# Checking tags in a structural encoding of interactive code

Executable checks of the mixed tags, framing, absolute addressing
and the additional bits introduced by a linked prefix.
-/

@[expose] public section

namespace CryptoOracle.Interactive.Examples.Structured
open StructuredCodeStorage
set_option maxRecDepth 6000

def caller : Code :=
  [.call, .native .halt, .native (.jump 1), .native (.branch .input 0 1 2)]

def front : Code := [.native .halt, .call]

theorem decode_call : instruction.decode (instruction.encode .call) = some .call := by decide

theorem decode_halt :
    instruction.decode (instruction.encode (.native .halt)) = some (.native .halt) := by decide

theorem decode_caller : codeEncoding.decode (codeEncoding.encode caller) = some caller := by
  decide

theorem malformed : codeEncoding.decode [true] = none := by decide

theorem measured : (codeEncoding.encode caller).length = 161 ∧
    EncodedStorage.addressCap caller = 3 ∧ relocationCost caller = 14 := by decide

theorem moved_three :
    (codeEncoding.encode (caller.map (CodeRelocation.instruction 3))).length = 203 := by
  rw [relocated_length, measured.1, measured.2.2]

theorem linked :
    let linked := CodeRelocation.host front caller
    linked = [.native .halt, .call, .call, .native .halt,
      .native (.jump 3), .native (.branch .input 2 3 4)] ∧
    (codeEncoding.encode linked).length = 241 := by decide

/-- Small code can still contain a large out-of-range jump. -/
theorem single_jump (target : Nat) :
    (codeEncoding.encode [.native (.jump target)]).length = 4 * target + 51 := by
  change (instruction.list.encode (.native (.jump target) :: [])).length = _
  rw [Machine.FiniteBitEncoding.list_encode_cons_length, jump_length]
  change 2 * (2 * target + 24) + 2 + 1 = _
  omega

theorem jumps (n : Nat) : (codeEncoding.encode (List.replicate n (.native (.jump n)))).length =
    n * (4 * n + 50) + 1 := by
  change (Machine.FiniteBitEncoding.encodeList instruction _).length = _
  rw [Machine.FiniteBitEncoding.encodeList_length, List.map_replicate, List.length_replicate,
    List.sum_replicate, jump_length, smul_eq_mul]
  ring

/-- A family of relocated programs with a growing number of calls and
growing jump targets. No uniform executable generator is inferred. -/
theorem family : PolynomialCode (fun n =>
    CodeRelocation.host (List.replicate n .call) (List.replicate n (.native (.jump n)))) := by
  apply PolynomialCode.host
  · apply PolynomialCode.of_targets (limit := fun _ => 0) _ PolynomiallyBounded.zero
    · intro n i hi
      simp at hi
    · simpa only [List.length_replicate] using PolynomiallyBounded.id
  · apply PolynomialCode.of_targets (limit := fun n => n) _ PolynomiallyBounded.id
    · intro n i hi
      simp at hi
      rcases hi with ⟨_, rfl⟩
      exact le_rfl
    · simpa only [List.length_replicate] using PolynomiallyBounded.id

end CryptoOracle.Interactive.Examples.Structured
