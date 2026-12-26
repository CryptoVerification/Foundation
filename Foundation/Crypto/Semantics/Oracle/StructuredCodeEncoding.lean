import Foundation.Crypto.Semantics.Oracle.StructuredCodeStorage
import Foundation.Crypto.Semantics.Oracle.CodeRelocation

/-! Quantitative laws for the existing structured interactive code.
A native instruction has a false tag and a call has a true tag. Each field
is framed by the list codec. Moving an absolute jump by one adds four bits
to this list, and moving all three branch addresses by one adds ten. -/
namespace CryptoOracle.Interactive.StructuredCodeStorage

open Machine
set_option backward.isDefEq.respectTransparency false

theorem roundtrip (code : Code) : codeEncoding.decode (codeEncoding.encode code) = some code :=
  codeEncoding.decode_encode code

theorem native_tag (i : Machine.Instruction) :
    instruction.encode (.native i) =
      [true,false,false] ++ Machine.StructuredCodeEncoding.instruction.encode i := rfl

theorem call_tag :
    instruction.encode .call =
      [true,true,false] ++ Machine.StructuredCodeEncoding.instruction.encode .halt := rfl

theorem call_ne_native (i : Machine.Instruction) :
    instruction.encode .call ≠ instruction.encode (.native i) := by
  rw [call_tag, native_tag]
  simp

theorem native_length (i : Machine.Instruction) :
    (instruction.encode (.native i)).length =
      3 + (Machine.StructuredCodeEncoding.instruction.encode i).length := by
  rw [native_tag, List.length_append]
  rfl

/-- The operand fields used by the native encoder. Only the length of
the public field encodings is needed for exact relocation costs. -/
private def fields :=
  Machine.ConfigurationEncoding.unary.prod (Machine.ConfigurationEncoding.bit.prod
    (Machine.ConfigurationEncoding.bit.prod Machine.ConfigurationEncoding.unary.triple))

private theorem fields_length (tag : Nat) (t bit : Bool) (b z o : Nat) :
    (fields.encode (tag,t,bit,b,z,o)).length = 2*tag + 2*b + 2*z + o + 9 := by
  simp [fields, FiniteBitEncoding.triple, Machine.ConfigurationEncoding.unary,
    Machine.ConfigurationEncoding.bit]
  omega

theorem jump_length (pc : Nat) :
    (instruction.encode (.native (.jump pc))).length = 2*pc + 24 := by
  rw [native_length]
  change 3 + (fields.encode (6,false,false,pc,0,0)).length = _
  rw [fields_length]
  omega

theorem branch_length (t : TapeId) (b z o : Nat) :
    (instruction.encode (.native (.branch t b z o))).length = 2*b + 2*z + o + 22 := by
  rw [native_length]
  let flag := match t with | .input => false | .output => true
  have e : Machine.StructuredCodeEncoding.instruction.encode (.branch t b z o) =
      fields.encode (5,flag,false,b,z,o) := by cases t <;> rfl
  rw [e, fields_length]
  omega

/-- Concatenating two instruction lists keeps just one list terminator. -/
theorem append_length (left right : Code) :
    (codeEncoding.encode (left ++ right)).length + 1 =
      (codeEncoding.encode left).length + (codeEncoding.encode right).length := by
  change (FiniteBitEncoding.encodeList instruction (left ++ right)).length + 1 =
    (FiniteBitEncoding.encodeList instruction left).length +
    (FiniteBitEncoding.encodeList instruction right).length
  simp only [FiniteBitEncoding.encodeList_length, List.map_append,
    List.sum_append, List.length_append]
  omega

theorem append_cap (left right : Code) :
    EncodedStorage.addressCap (left ++ right) =
      EncodedStorage.addressCap left + EncodedStorage.addressCap right := by
  induction left with
  | nil => simp [EncodedStorage.addressCap]
  | cons i rest ih =>
    cases i <;> simp only [List.cons_append, EncodedStorage.addressCap, ih, Nat.add_assoc]

/-- Unary absolute addresses force the total cap and the instruction count
to fit within the encoded length, even for jumps outside the code. -/
theorem count_cap_le (code : Code) :
    code.length + EncodedStorage.addressCap code ≤ (codeEncoding.encode code).length := by
  induction code with
  | nil => exact Nat.zero_le _
  | cons i rest ih =>
    change _ ≤ (instruction.list.encode (i :: rest)).length
    rw [FiniteBitEncoding.list_encode_cons_length]
    change _ ≤ 2 * (instruction.encode i).length + 2 + (codeEncoding.encode rest).length
    cases i with
    | call => simp only [List.length_cons, EncodedStorage.addressCap]; omega
    | native op =>
      have hi : op.addressCap ≤ (instruction.encode (.native op)).length := by
        cases op <;> simp only [Machine.Instruction.addressCap]
        all_goals first | exact Nat.zero_le _ | rw [jump_length]; omega | rw [branch_length]; omega
      simp only [List.length_cons, EncodedStorage.addressCap]
      omega

theorem cap_le_of_targets (code : Code) (limit : Nat)
    (h : ∀ i : Machine.Instruction, Instruction.native i ∈ code → i.addressCap ≤ limit) :
    EncodedStorage.addressCap code ≤ limit * code.length := by
  induction code with
  | nil => simp [EncodedStorage.addressCap]
  | cons i rest ih =>
    have ht := ih (fun op hop => h op (List.mem_cons_of_mem _ hop))
    cases i with
    | call => rw [List.length_cons, Nat.mul_succ, EncodedStorage.addressCap]; omega
    | native op =>
      have hi := h op (by simp)
      rw [List.length_cons, Nat.mul_succ, EncodedStorage.addressCap]
      omega

theorem length_le_of_targets (code : Code) (limit : Nat)
    (h : ∀ i : Machine.Instruction, Instruction.native i ∈ code → i.addressCap ≤ limit) :
    (codeEncoding.encode code).length ≤ (10*limit + 54) * code.length + 1 := by
  have hc := cap_le_of_targets code limit h
  rw [Nat.add_mul, Nat.mul_assoc]
  have hl := code_length code
  omega

/-- Extra list-encoded bits per unit of absolute relocation. -/
def weight : Instruction → Nat
  | .native (.jump _) => 4
  | .native (.branch ..) => 10
  | _ => 0

def relocationCost (code : Code) : Nat := (code.map weight).sum

theorem relocationCost_le (code : Code) : relocationCost code ≤ 10 * code.length := by
  induction code with
  | nil => exact Nat.zero_le _
  | cons i rest ih =>
    have hi : weight i ≤ 10 := by
      cases i with
      | call => decide
      | native op => cases op <;> simp only [weight] <;> decide
    change weight i + relocationCost rest ≤ _
    rw [List.length_cons]
    omega

theorem instruction_relocation (base : Nat) (i : Instruction) :
    2 * (instruction.encode (CodeRelocation.instruction base i)).length =
      2 * (instruction.encode i).length + base * weight i := by
  cases i with
  | call => simp [CodeRelocation.instruction, weight]
  | native op =>
    cases op <;> simp [CodeRelocation.instruction, CodeRelocation.native, weight,
      jump_length, branch_length] <;> omega

theorem relocated_length (base : Nat) (code : Code) :
    (codeEncoding.encode (code.map (CodeRelocation.instruction base))).length =
      (codeEncoding.encode code).length + base * relocationCost code := by
  induction code with
  | nil => simp [relocationCost]
  | cons i rest ih =>
    have h := instruction_relocation base i
    have c : relocationCost (i::rest) = weight i + relocationCost rest := rfl
    rw [c, Nat.mul_add, List.map_cons]
    unfold codeEncoding at ih ⊢
    rw [FiniteBitEncoding.list_encode_cons_length, FiniteBitEncoding.list_encode_cons_length, ih]
    omega

theorem host_length (before source : Code) :
    (codeEncoding.encode (CodeRelocation.host before source)).length + 1 =
      (codeEncoding.encode before).length + (codeEncoding.encode source).length +
        before.length * relocationCost source := by
  rw [CodeRelocation.host, append_length, relocated_length, Nat.add_assoc]

theorem host_length_le (before source : Code) :
    (codeEncoding.encode (CodeRelocation.host before source)).length + 1 ≤
      (codeEncoding.encode before).length + (codeEncoding.encode source).length +
        before.length * (10 * source.length) := by
  rw [host_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (relocationCost_le source)) _

end CryptoOracle.Interactive.StructuredCodeStorage
