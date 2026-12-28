module

public import Foundation.Oracle.StructuredCodeEncoding
public import Foundation.Symmetric.SecretPrefixMAC.WholeReduction

/-!
# Code, time and storage costs for a secret-prefix MAC

Concrete code, time and state bounds of the actual compiled image.
The transition and working set bounds use the caller profile alone.
Including the observer's complete record also uses the public budgets.
-/

public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native

/-- In the structural encoding the one static vector slot costs 26 bits. -/
theorem image_length (code : Code) : encoded (link .simulate code) = encoded code + 26 := by
  have h : encoded (link .simulate code) + 1 = encoded code + encoded [.call] :=
    StructuredCodeStorage.append_length code [.call]
  have last : encoded [.call] = 27 := by decide
  omega

theorem image_cap (code : Code) (addr : Nat)
    (h : ∀ instr, Instruction.native instr ∈ code → instr.addressCap ≤ addr) :
    encoded (link .simulate code) ≤ (10 * addr + 54) * code.length + 27 := by
  rw [image_length]
  have hc : encoded code ≤ (10 * addr + 54) * code.length + 1 :=
    StructuredCodeStorage.length_le_of_targets code addr h
  omega

theorem load_encoded (code : Code) :
    (StructuredCodeStorage.codeEncoding.decode
      (StructuredCodeStorage.codeEncoding.encode (link .simulate code))).bind load =
      some (.simulate, code) := by
  rw [StructuredCodeStorage.roundtrip, Option.bind_some, load_link]

variable {s : Settings} (p : Profile s)

theorem duration_eq (i : Nat) : duration p i =
    p.fuel i * (SimulatorUniform.uniformTime (s.n i) (s.κ i) (p.fuel i) + 2) + 1 := rfl

theorem duration_polynomial : PolynomiallyBounded (duration p) :=
  (p.fuelPoly.mul ((SimulatorUniform.uniformTime_polynomial p.digestPoly p.payloadPoly
    p.fuelPoly).add (PolynomiallyBounded.const 2))).add (PolynomiallyBounded.const 1)

theorem workSpace_polynomial : PolynomiallyBounded (workSpace p) := by
  have c := PolynomiallyBounded.const
  have h := SimulatorUniform.uniformSpace_polynomial p.digestPoly p.payloadPoly p.fuelPoly
  have table := (((((c 3).mul p.digestPoly).add ((c 2).mul p.payloadPoly)).add (c 4)).mul
    p.fuelPoly).add (c 1)
  exact p.roomPoly.add (((h.add table).add p.digestPoly).add (c 1))

theorem transferred_polynomial : PolynomiallyBounded (transferred p) := by
  have c := PolynomiallyBounded.const
  have entry := (p.fuelPoly.mul (((c 2).mul p.payloadPoly).add (c 2))).add (c 3)
  exact p.fuelPoly.mul (((p.roomPoly.add entry).add p.digestPoly).add (c 1))

theorem queries_polynomial (g : Growth s) : PolynomiallyBounded (queries s) :=
  ((g.hashes.add g.signatures).add g.compressions).add (PolynomiallyBounded.const 1)

theorem historySpace_polynomial (g : Growth s) : PolynomiallyBounded (historySpace p) :=
  MergeJoint.Storage.bound_polynomial p.payloadPoly p.digestPoly
    (PolynomiallyBounded.mono (fun i => (Nat.le_succ _).trans (s.hashBlocks i)) g.blocks)
    (PolynomiallyBounded.mono (fun i => (Nat.le_add_right _ _).trans (s.signBlocks i)) g.blocks)
    g.hashes g.signatures g.compressions p.roomPoly

theorem storage_polynomial (g : Growth s) (image : Code) :
    PolynomiallyBounded (storage p image) :=
  ((((PolynomiallyBounded.const (encoded image)).add (inputLength_polynomial p)).add
    (workSpace_polynomial p)).add (transferred_polynomial p)).add (historySpace_polynomial p g)

/-- Every physical sample satisfies the same bounds. In particular the
code in the polynomial estimate is the actual code emitted by the proof. -/
theorem resources (g : Growth s) {F : InstanceFamily (source s)}
    {A : AdversaryFamily (source s) F} (W : (sourceRuntime p).Witness F A) :
    let image := ((wholeReduction p).mapWitness F A W).code
    encoded image = encoded W.code + 26 ∧ PolynomiallyBounded (inputLength s) ∧
      PolynomiallyBounded (queries s) ∧ PolynomiallyBounded (duration p) ∧
      PolynomiallyBounded (storage p image) ∧ ∀ i, MeasuredWithin p image i :=
  ⟨image_length W.code, inputLength_polynomial p, queries_polynomial g, duration_polynomial p,
    storage_polynomial p g _, emitted_bounds p W⟩

end Foundation.Symmetric.SecretPrefixMAC.Whole
