module

public import Foundation.Hash.Native.Runtime.LinkedHash
public import Foundation.Oracle.StructuredCodeFamilies

/-!
# Structural sizes of hash programs

Structural sizes for two existing hash programs. The specialized
straight-line code contains every block. The runtime program embeds the
public initial and terminal values. Its instruction count and address
bounds depend only on their widths.
-/

public section

namespace Foundation.Hash.Native.Structured
open CryptoOracle CryptoOracle.Interactive Machine
open CryptoOracle.Interactive.StructuredCodeStorage
open CryptoOracle.Interactive.EncodedStorage (addressCap)

theorem straight_cap (actions : List StraightLine.Action) :
    addressCap (StraightLine.code actions) = 0 := by
  induction actions with
  | nil => rfl
  | cons a rest ih =>
    change addressCap (.native (StraightLine.instruction a) :: StraightLine.code rest) = 0
    rw [addressCap, ih]
    cases a with
    | write t bit => cases bit <;> rfl
    | _ => rfl

theorem compression_cap (n : Nat) (bits : List Bool) :
    addressCap (compressionCode n bits) = 0 := by
  rw [compressionCode, append_cap, straight_cap]
  rfl

theorem iteration_cap (n : Nat) (blocks : List (List Bool)) :
    addressCap (iterationCode n blocks) = 0 := by
  induction blocks with
  | nil => rfl
  | cons b rest ih => rw [iterationCode, append_cap, compression_cap, ih]

theorem iteration_length (n w : Nat) (blocks : List (List Bool))
    (hw : ∀ b ∈ blocks, b.length = w) :
    (iterationCode n blocks).length = blocks.length * (2 * n + 3 * w + 1) + 1 := by
  induction blocks with
  | nil => simp [iterationCode]
  | cons b rest ih =>
    rw [iterationCode, List.length_append, compressionCode_length, hw b (by simp),
      ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)), List.length_cons,
        Nat.add_mul rest.length 1, Nat.one_mul]
    omega

theorem prefixFree_cap (initial terminal : List Bool) (message : List (List Bool)) :
    addressCap (prefixFreeCode initial terminal message) = 0 := by
  rw [prefixFreeCode, initializedCode, append_cap, straight_cap, iteration_cap]

theorem prefixFree_length {n κ : Nat} (initial : Bits n) (terminal : Bits κ)
    (message : List (Bits κ)) :
    (prefixFreeCode initial.toList terminal.toList (message.map Bits.toList)).length =
      3 * n + (message.length + 1) * (2 * n + 3 * (κ + 1) + 1) + 1 := by
  have hw : ∀ b ∈ markedBlocks terminal.toList (message.map Bits.toList), b.length = κ + 1 := by
    intro b hb
    simp only [markedBlocks, Foundation.Hash.encode, List.map_append, List.map_map,
      List.map_singleton, List.mem_append, List.mem_map, List.mem_singleton] at hb
    rcases hb with ⟨x, _, rfl⟩ | rfl <;> simp
  rw [prefixFreeCode, initializedCode, List.length_append, iteration_length _ _ _ hw]
  simp [StraightLine.code, markedBlocks, Nat.add_assoc]

theorem prefixFree_polynomial {d k : Nat → Nat} (hd : PolynomiallyBounded d)
    (hk : PolynomiallyBounded k) (initial : ∀ j, Bits (d j)) (terminal : ∀ j, Bits (k j))
    (message : ∀ j, List (Bits (k j)))
    (hm : PolynomiallyBounded (fun j => (message j).length)) :
    PolynomialCode (fun j =>
      prefixFreeCode (initial j).toList (terminal j).toList ((message j).map Bits.toList)) := by
  constructor
  · simp only [prefixFree_length]
    have block := (((PolynomiallyBounded.const 2).mul hd).add ((PolynomiallyBounded.const 3).mul
      (hk.add (PolynomiallyBounded.const 1)))).add (PolynomiallyBounded.const 1)
    exact (((PolynomiallyBounded.const 3).mul hd).add
      ((hm.add (PolynomiallyBounded.const 1)).mul block)).add (PolynomiallyBounded.const 1)
  · simp only [prefixFree_cap]
    exact PolynomiallyBounded.zero

/-- Each fixed-width copy cell has a branch and two jumps. -/
theorem copy_cap (base width fault : Nat) (end_le : base + 7 * width ≤ fault) :
    addressCap (FixedWidthCopy.code base width fault) ≤ width * (3 * fault) := by
  induction width generalizing base with
  | zero => simp [FixedWidthCopy.code, addressCap]
  | succ width ih =>
    have cell : addressCap (FixedWidthCopy.cellCode base fault) ≤ 3 * fault := by
      simp [FixedWidthCopy.cellCode, FixedWidthCopy.cellCodeWith,
        addressCap, Machine.Instruction.addressCap]
      omega
    have rest := ih (base + 7) (by omega)
    rw [FixedWidthCopy.code, append_cap, Nat.succ_mul]
    omega

theorem loop_cap (base n : Nat) (terminal : List Bool) :
    addressCap (runtimeLoopCode base n terminal) ≤
      (3 * terminal.length + 2) * runtimeFaultPc base n terminal.length := by
  let fault := runtimeFaultPc base n terminal.length
  have h : base + 1 + n + 3 + 7 * terminal.length ≤ fault := by
    unfold fault runtimeFaultPc runtimeHaltPc runtimeTerminalPc runtimeJumpPc
    omega
  have copy := copy_cap _ _ _ h
  have head : addressCap [runtimeBranch base n terminal.length] ≤ fault := by
    simp [runtimeBranch, addressCap, Machine.Instruction.addressCap, fault,
      runtimeFaultPc, runtimeHaltPc, runtimeTerminalPc, runtimeJumpPc]
    omega
  have data : addressCap (runtimeDataCode (base + 1) n terminal.length fault) ≤
      terminal.length * (3 * fault) := by
    rw [runtimeDataCode, runtimePrepareCode, append_cap, append_cap, append_cap,
      straight_cap, straight_cap]
    simpa only [addressCap, zero_add, add_zero] using copy
  rw [runtimeLoopCode, append_cap, append_cap, append_cap, append_cap, compression_cap]
  change _ + addressCap (runtimeDataCode (base + 1) n terminal.length fault) +
    base + 0 + 0 ≤ (3 * terminal.length + 2) * fault
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm terminal.length fault, ← Nat.mul_assoc,
    Nat.mul_comm (3 * fault) terminal.length]
  omega

theorem runtime_cap (initial terminal : List Bool) :
    addressCap (runtimeHashCode initial terminal) ≤
      (3 * terminal.length + 2) * (7 * initial.length + 11 * terminal.length + 13) := by
  rw [runtimeHashCode, append_cap, straight_cap, zero_add]
  apply (loop_cap _ _ _).trans
  apply Nat.mul_le_mul_left
  unfold runtimeFaultPc runtimeHaltPc runtimeTerminalPc runtimeJumpPc
  omega

theorem runtime_polynomial {initial terminal : Nat → List Bool}
    (hi : PolynomiallyBounded (fun n => (initial n).length))
    (ht : PolynomiallyBounded (fun n => (terminal n).length)) :
    PolynomialCode (fun n => runtimeHashCode (initial n) (terminal n)) := by
  have count := (((PolynomiallyBounded.const 7).mul hi).add
    ((PolynomiallyBounded.const 11).mul ht)).add (PolynomiallyBounded.const 13)
  constructor
  · simp only [runtimeHashCode_length]
    exact count
  · exact PolynomiallyBounded.mono (fun n => runtime_cap (initial n) (terminal n))
      ((((PolynomiallyBounded.const 3).mul ht).add (PolynomiallyBounded.const 2)).mul count)

/-- The physical prefix's relocation cost is included. -/
theorem linked_polynomial {initial terminal : Nat → List Bool}
    (hi : PolynomiallyBounded (fun n => (initial n).length))
    (ht : PolynomiallyBounded (fun n => (terminal n).length)) :
    PolynomialCode (fun n => runtimeLinkedHashCode (initial n) (terminal n)) :=
  (PolynomialCode.fixed runtimeNativePrefix).host (runtime_polynomial hi ht)

end Foundation.Hash.Native.Structured
