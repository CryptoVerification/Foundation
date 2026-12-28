module

public import Foundation.Oracle.StructuredCodeEncoding

/-!
# Size conditions on families of generated programs

Size conditions for generated code. The family may vary with n.
These lemmas bound representations and leave uniform execution obligations
to the machine model.
-/

@[expose] public section

namespace CryptoOracle.Interactive.StructuredCodeStorage

open Machine Foundation.Probability
universe u

structure PolynomialCode (code : Nat → Code) : Prop where
  count : PolynomiallyBounded (fun n => (code n).length)
  addresses : PolynomiallyBounded (fun n => EncodedStorage.addressCap (code n))

structure PolynomialProgram (p : Nat → Machine.Program) : Prop where
  count : PolynomiallyBounded (fun n => (p n).length)
  addresses : PolynomiallyBounded (fun n => (p n).addressCap)

namespace PolynomialCode
variable {code other : Nat → Code}

theorem fixed (c : Code) : PolynomialCode (fun _ => c) :=
  ⟨PolynomiallyBounded.const _, PolynomiallyBounded.const _⟩

theorem of_targets {limit : Nat → Nat}
    (count : PolynomiallyBounded (fun n => (code n).length)) (targets : PolynomiallyBounded limit)
    (h : ∀ n (i : Machine.Instruction), Instruction.native i ∈ code n → i.addressCap ≤ limit n) :
    PolynomialCode code :=
  ⟨count, PolynomiallyBounded.mono (fun n => cap_le_of_targets _ _ (h n)) (targets.mul count)⟩

theorem encoded (h : PolynomialCode code) :
    PolynomiallyBounded (fun n => (codeEncoding.encode (code n)).length) :=
  PolynomiallyBounded.mono (fun n => code_length (code n))
    ((((PolynomiallyBounded.const 10).mul h.addresses).add
      ((PolynomiallyBounded.const 54).mul h.count)).add (PolynomiallyBounded.const 1))

theorem iff_encoded :
    PolynomialCode code ↔ PolynomiallyBounded (fun n => (codeEncoding.encode (code n)).length) := by
  refine ⟨encoded, fun h => ?_⟩
  exact ⟨PolynomiallyBounded.mono (fun n => (Nat.le_add_right _ _).trans (count_cap_le (code n))) h,
    PolynomiallyBounded.mono (fun n => (Nat.le_add_left _ _).trans (count_cap_le (code n))) h⟩

theorem append (h : PolynomialCode code) (g : PolynomialCode other) :
    PolynomialCode (fun n => code n ++ other n) := by
  constructor
  · simp only [List.length_append]
    exact h.count.add g.count
  · simp only [append_cap]
    exact h.addresses.add g.addresses

theorem relocate {base : Nat → Nat} (h : PolynomialCode code) (hb : PolynomiallyBounded base) :
    PolynomialCode (fun n => (code n).map (CodeRelocation.instruction (base n))) := by
  rw [iff_encoded]
  simp only [relocated_length]
  exact h.encoded.add (hb.mul (PolynomiallyBounded.mono (fun n => relocationCost_le (code n))
    ((PolynomiallyBounded.const 10).mul h.count)))

theorem host (h : PolynomialCode code) (g : PolynomialCode other) :
    PolynomialCode (fun n => CodeRelocation.host (code n) (other n)) :=
  h.append (g.relocate h.count)

/-- A fixed finite compiler has an explicit additive bound for every
source. Composition charges the two transformations in sequence. -/
def overhead : Compiler → Nat
  | .identity => 0
  | .suffix tail => (codeEncoding.encode tail).length - 1
  | .constant target => (codeEncoding.encode target).length
  | .comp first second => overhead first + overhead second

theorem compiler_length (c : Compiler) (src : Code) :
    (codeEncoding.encode (c.run src)).length ≤ (codeEncoding.encode src).length + overhead c := by
  induction c generalizing src with
  | identity => exact le_rfl
  | suffix tail =>
    rw [Compiler.run, overhead]
    have h := append_length src tail
    omega
  | constant target => exact Nat.le_add_left _ _
  | comp first second h₁ h₂ =>
    rw [Compiler.run, overhead, ← Nat.add_assoc]
    exact (h₂ _).trans (Nat.add_le_add_right (h₁ _) _)

theorem compiled (h : PolynomialCode code) (compiler : Nat → Compiler)
    (cost : PolynomiallyBounded (fun n => overhead (compiler n))) :
    PolynomialCode (fun n => (compiler n).run (code n)) :=
  iff_encoded.mpr (PolynomiallyBounded.mono (fun n => compiler_length (compiler n) (code n))
    (h.encoded.add cost))

end PolynomialCode

theorem native_cap (p : Machine.Program) :
    EncodedStorage.addressCap (p.map Instruction.native) = p.addressCap := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, EncodedStorage.addressCap, Machine.Program.addressCap, ih]

/-- A framed one-bit tag costs six extra list-encoded bits per instruction. -/
theorem native_code_length (p : Machine.Program) :
    (codeEncoding.encode (p.map Instruction.native)).length =
      (Machine.StructuredCodeEncoding.program.encode p).length + 6 * p.length := by
  induction p with
  | nil => rfl
  | cons i rest ih =>
    unfold codeEncoding Machine.StructuredCodeEncoding.program at ih ⊢
    rw [List.map_cons, FiniteBitEncoding.list_encode_cons_length,
      FiniteBitEncoding.list_encode_cons_length, native_length, ih, List.length_cons]
    omega

namespace PolynomialProgram

variable {p : Nat → Machine.Program}

theorem fixed (c : Machine.Program) : PolynomialProgram (fun _ => c) :=
  ⟨PolynomiallyBounded.const _, PolynomiallyBounded.const _⟩

theorem encoded (h : PolynomialProgram p) :
    PolynomiallyBounded (fun n => (Machine.StructuredCodeEncoding.program.encode (p n)).length) :=
  PolynomiallyBounded.mono (fun n => Machine.StructuredCodeEncoding.program_length_le (p n))
    ((((PolynomiallyBounded.const 10).mul h.addresses).add
      ((PolynomiallyBounded.const 48).mul h.count)).add (PolynomiallyBounded.const 1))

theorem native (h : PolynomialProgram p) :
    PolynomialCode (fun n => (p n).map Instruction.native) := by
  constructor
  · simp only [List.length_map]
    exact h.count
  · simp only [native_cap]
    exact h.addresses

end PolynomialProgram

theorem bound_family {code : Nat → Code} (c : PolynomialCode code)
    {initialPc initialExtent horizon stateIncrement responseCap : Nat → Nat}
    (hPc : PolynomiallyBounded initialPc) (hExtent : PolynomiallyBounded initialExtent)
    (hTime : PolynomiallyBounded horizon) (hIncrement : PolynomiallyBounded stateIncrement)
    (hResponse : PolynomiallyBounded responseCap) :
    PolynomiallyBounded (fun n => bound (code n) (initialPc n) (initialExtent n) (horizon n)
      (stateIncrement n) (responseCap n)) := by
  have hc := hExtent.add (hTime.mul ((hIncrement.add hResponse).add (PolynomiallyBounded.const 2)))
  have hp := hPc.add (hTime.mul (c.addresses.add (PolynomiallyBounded.const 1)))
  have hq := (((PolynomiallyBounded.const 2).mul (hc.pow 2)).add
    ((PolynomiallyBounded.const 5).mul hc)).add (PolynomiallyBounded.const 1)
  exact (((((PolynomiallyBounded.const 2).mul c.encoded).add
    ((PolynomiallyBounded.const 8).mul hp)).add ((PolynomiallyBounded.const 72).mul hq)).add
    ((PolynomiallyBounded.const 4).mul hc)).add (PolynomiallyBounded.const 101)

/-- One polynomial covers all reachable prefixes, with code, tapes, trace,
intermediate transfer buffers and the specified external state retained. -/
theorem family_peak {State : Nat → Type u} (E : ∀ n, FiniteBitEncoding (State n))
    (stateSize : ∀ n, State n → Nat)
    (hState : ∀ n state, ((E n).encode state).length ≤ stateSize n state)
    (code : Nat → Code) (oracle : ∀ n, BitOracle (State n))
    (stateIncrement responseCap horizon : Nat → Nat)
    (hOracle : ∀ n state request result, result ∈ (oracle n state request).support →
      stateSize n result.1 ≤ stateSize n state + stateIncrement n ∧ result.2.length ≤ responseCap n)
    (start : ∀ n, Configuration (State n)) (c : PolynomialCode code)
    (hPc : PolynomiallyBounded (fun n => ConfigurationEncoding.pc (start n).control))
    (hExtent : PolynomiallyBounded (fun n => ControllerExtent.frameExtent (stateSize n) (start n)))
    (hTime : PolynomiallyBounded horizon) (hIncrement : PolynomiallyBounded stateIncrement)
    (hResponse : PolynomiallyBounded responseCap) :
    ∃ b : Nat → Nat, PolynomiallyBounded b ∧
      ∀ n elapsed, elapsed ≤ horizon n → ∀ target ∈
        (TimedExecution.eval (Reification.timedStep (code n) (oracle n)) elapsed (start n)).support,
        ((completeEncoding (E n)).encode (code n, target)).length ≤ b n :=
  ⟨_, bound_family c hPc hExtent hTime hIncrement hResponse,
    fun n elapsed he target ht => peak (E n) (stateSize n) (hState n)
      (code n) (oracle n) _ _ (hOracle n) _ elapsed he (start n) target ht⟩

end CryptoOracle.Interactive.StructuredCodeStorage
