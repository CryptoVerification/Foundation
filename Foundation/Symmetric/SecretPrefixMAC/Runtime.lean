module

public import Foundation.Oracle.WholeRuntime
public import Foundation.Symmetric.SecretPrefixMAC.Goal
public import Foundation.Symmetric.SecretPrefixMAC.Source
public import Foundation.Symmetric.SecretPrefixMAC.Verification

/-!
# A uniform runtime for the secret-prefix MAC caller

One fixed caller with a unary parameter tape. The two public strings
are separate read-only tapes of the service. Neither the widths nor these
strings occur in the generated code. The source class is characterized
solely by its own operational implementation predicate.
-/

@[expose] public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle CryptoOracle.Interactive CryptoOracle.Interactive.ServiceCompiler
open Foundation.Hash.Native Foundation.Probability
set_option maxHeartbeats 800000

structure Profile (s : Settings) where
  fuel : Nat → Nat
  room : Nat → Nat
  fuelPoly : PolynomiallyBounded fuel
  roomPoly : PolynomiallyBounded room
  payloadPoly : PolynomiallyBounded s.κ
  digestPoly : PolynomiallyBounded s.n

def input (i : Nat) : Buffer := Machine.encodeSecurityParameter i

@[simp] theorem input_length (i : Nat) : (input i).length = i + 1 := by
  simp [input, Machine.encodeSecurityParameter]

theorem input_polynomial : PolynomiallyBounded (fun i => (input i).length) := by
  simp only [input_length]
  exact PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)

variable {s : Settings} (p : Profile s)

def inputLength (s : Settings) (i : Nat) :=
  (input i).length + ((s.initial i).toList.length + 1) + ((s.terminal i).toList.length + 1)

theorem inputLength_eq (s : Settings) (i : Nat) :
    inputLength s i = i + 1 + (s.n i + 1) + (s.κ i + 1) := by
  simp [inputLength]

include p in
theorem inputLength_polynomial : PolynomiallyBounded (inputLength s) := by
  have c := PolynomiallyBounded.const 1
  have e : inputLength s = fun i => i + 1 + (s.n i + 1) + (s.κ i + 1) :=
    funext (inputLength_eq s)
  rw [e]
  exact ((PolynomiallyBounded.id.add c).add (p.digestPoly.add c)).add (p.payloadPoly.add c)

def ImplementsFamily {F : InstanceFamily (source s)}
    (A : AdversaryFamily (source s) F) (code : Code) : Prop :=
  ∀ i, Implements (wire (s.κ i) (s.n i)) code (p.room i) (p.fuel i)
    (.initial () (input i)) (A i).val

def SourceBounds (code : Code) : Prop :=
  ∀ i key out, out ∈ (Source.execution (Foundation.Hash.realWorld (s.initial i) (s.terminal i))
    key code (input i) (p.fuel i) []).support →
    ∃ f, out = some f ∧ Within (Source.limits (s.κ i) (s.n i) (p.room i)) (p.room i) (p.fuel i) f ∧
      f.calls.length + 1 ≤ queries s i ∧ f.answer.length ≤ p.room i

noncomputable def sourceRuntime : WholeRuntime (source s) where
  ExecutesWithin _ := SourceBounds p
  Realizes _ A code := ImplementsFamily p A code ∧
    ∀ i, Source.game (Foundation.Hash.realWorld (s.initial i) (s.terminal i))
      [] (s.messageLimit i) code (input i) (p.fuel i) =
        publicConstructedGame (s.initial i) (s.terminal i) (s.messageLimit i) (A i).val

variable {F : InstanceFamily (source s)} {A : AdversaryFamily (source s) F}

theorem source_bounds {code : Code} (h : ImplementsFamily p A code) :
    SourceBounds p code := by
  intro i key out ho
  obtain ⟨f, eq, hf, result, hr, _, he, ha⟩ :=
    Source.full_execution _ key (h i) [] out ho
  refine ⟨f, eq, hf, ?_, ha⟩
  rw [he]
  exact Nat.succ_le_succ ((MergeJoint.public_queries (A i).val
      (A i).property).trace_length_le _ _ _ hr)

/-- No fact about the target, and no semantic or termination proof as
input to code generation. The source implementation suffices. -/
def witness (code : Code) (h : ImplementsFamily p A code) :
    (sourceRuntime p).Witness F A where
  code := code
  executes := source_bounds p h
  realizes := ⟨h, fun i => Source.constructed_eq (h i) _ _ _⟩

theorem source_admissible_iff :
    (sourceRuntime p).adversaries.admissible F A ↔ ∃ code, ImplementsFamily p A code := by
  rw [WholeRuntime.admissible_iff_nonempty]
  constructor
  · rintro ⟨W⟩
    exact ⟨W.code, W.realizes.1⟩
  · rintro ⟨code, h⟩
    exact ⟨witness p code h⟩

end Foundation.Symmetric.SecretPrefixMAC.Whole
