module

public import Foundation.Hash.Native.PublicWorldResources
public import Foundation.Hash.StructuredHashCode
public import Foundation.Oracle.StructuredPacketStorage

/-!
# Structural storage bounds for hash callers

Structural caller memory for the specialized ideal hash and the
continuing two-window native world. Both use their existing transitions.
Changing the representation introduces no serialization instructions.
-/

@[expose] public section

namespace Foundation.Hash.Native.Structured
open CryptoOracle CryptoOracle.Interactive Machine Foundation.Probability
open TimedExecution CryptoOracle.Interactive.StructuredCodeStorage

variable {n κ : Nat}

def specializedBound (initial : Bits n) (terminal : Bits κ) (message : List (Bits κ))
    (inputLength tableLength : Nat) : Nat :=
  bound (prefixFreeCode initial.toList terminal.toList (message.map Bits.toList)) 0
    (entryIncrement n κ * tableLength + 1 + inputLength + 2)
    (3 * n + (message.length + 1) * (7 * n + 5 * κ + 11) + 1) (entryIncrement n κ) n

theorem specialized_peak (initial : Bits n) (terminal : Bits κ)
    (message : List (Bits κ)) (input : List Bool) (table : IdealTable n κ)
    (elapsed : Nat) (within : elapsed ≤ 3 * n + (message.length + 1) * (7 * n + 5 * κ + 11) + 1)
    (target : Configuration (IdealTable n κ))
    (support : target ∈ (Reification.eval
      (prefixFreeCode initial.toList terminal.toList (message.map Bits.toList))
      (idealCompression n κ) elapsed (Configuration.initial table input)).support) :
    ((completeEncoding (tableEncoding n κ)).encode
      (prefixFreeCode initial.toList terminal.toList (message.map Bits.toList), target)).length ≤
      specializedBound initial terminal message input.length table.length := by
  rw [← Reification.timed_eval_eq] at support
  have hp := peak (tableEncoding n κ) (tableSize n κ)
    (fun state => (tableEncoding_length _ _ state).le) _ (idealCompression n κ)
    (entryIncrement n κ) n
    (fun state request answer ha => by
      have h := idealCompression_growth n κ state request answer ha
      exact ⟨h.1, h.2.le⟩)
    _ elapsed within (Configuration.initial table input) target support
  have he : ControllerExtent.frameExtent (tableSize n κ) (Configuration.initial table input) ≤
      entryIncrement n κ * table.length + 1 + input.length + 2 := by
    have h := Tape.cells_ofBits_le input
    change max (entryIncrement n κ * table.length + 1)
      (max (max (Tape.ofBits input).cells 1) 0) ≤ _
    omega
  exact hp.trans (bound_mono _ (Nat.le_refl 0) he (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))

theorem entry_polynomial {d k : Nat → Nat} (hd : PolynomiallyBounded d)
    (hk : PolynomiallyBounded k) : PolynomiallyBounded (fun j => entryIncrement (d j) (k j)) :=
  (((PolynomiallyBounded.const 4).mul ((hd.add hk).add (PolynomiallyBounded.const 1))).add
    ((PolynomiallyBounded.const 2).mul hd)).add (PolynomiallyBounded.const 4)

theorem specialized_polynomial {d k : Nat → Nat} (hd : PolynomiallyBounded d)
    (hk : PolynomiallyBounded k) (initial : ∀ j, Bits (d j)) (terminal : ∀ j, Bits (k j))
    (message : ∀ j, List (Bits (k j))) (hm : PolynomiallyBounded (fun j => (message j).length))
    {inputLength tableLength : Nat → Nat}
    (hi : PolynomiallyBounded inputLength) (ht : PolynomiallyBounded tableLength) :
    PolynomiallyBounded (fun j =>
      specializedBound (initial j) (terminal j) (message j) (inputLength j) (tableLength j)) := by
  have entry := entry_polynomial hd hk
  have extent := (((entry.mul ht).add (PolynomiallyBounded.const 1)).add hi).add
    (PolynomiallyBounded.const 2)
  have block := (((PolynomiallyBounded.const 7).mul hd).add
    ((PolynomiallyBounded.const 5).mul hk)).add (PolynomiallyBounded.const 11)
  have time := (((PolynomiallyBounded.const 3).mul hd).add
    ((hm.add (PolynomiallyBounded.const 1)).mul block)).add (PolynomiallyBounded.const 1)
  exact bound_family (prefixFree_polynomial hd hk initial terminal message hm)
    PolynomiallyBounded.zero extent time entry hd

/-- Retain the two service code blocks, the flag, the common trace, and
the entire packet-response frame containing the caller code and state. -/
def worldEncoding {State : Type*} (d k : Nat) (ES : FiniteBitEncoding State) :=
  codeEncoding.prod (codeEncoding.prod (Machine.ConfigurationEncoding.bit.prod
    (ConfigurationEncoding.trace.prod (PacketResponseEncoding.completeEncoding
      (nativeWorldEncoding (n := d) (κ := k)) ES (ConfigurationEncoding.frame
        (tableEncoding d k))))))

def worldBound (initial : Bits n) (terminal : Bits κ) (prior : List (List Bool × List Bool))
    (callerCode : Code) (initialSize horizon stateIncrement responseCap : Nat) : Nat :=
  2 * (codeEncoding.encode (runtimeLinkedHashCode initial.toList terminal.toList)).length +
    2 * (codeEncoding.encode NativeCompressionCall.code).length +
    2 * (ConfigurationEncoding.trace.encode prior).length + 6 +
    PacketResponseEncoding.bitBoundWith callerCode [] nativeWorldComponentBound runtimeRawSavedBound
      initialSize horizon
      (PacketResponseGrowth.increment callerCode (nativeWorldIncrement initial terminal)
        0 0 stateIncrement responseCap)

theorem world_peak {State : Type*} (ES : FiniteBitEncoding State)
    (stateSize : State → Nat) (hState : ∀ state, (ES.encode state).length ≤ stateSize state)
    (initial : Bits n) (terminal : Bits κ) (prior : List (List Bool × List Bool))
    (callerCode : Code) (callerOracle : BitOracle State) (stateIncrement responseCap : Nat)
    (hOracle : ∀ state request result, result ∈ (callerOracle state request).support →
      stateSize result.1 ≤ stateSize state + stateIncrement ∧ result.2.length ≤ responseCap)
    (start target : PacketResponseSource.Control (NativeWorldComponent n κ) State
      (Configuration (IdealTable n κ))) (horizon elapsed : Nat) (within : elapsed ≤ horizon)
    (support : target ∈ (TimedExecution.eval (nativeWorldCallerStep initial terminal prior
          callerCode callerOracle)
      elapsed start).support) :
    ((worldEncoding n κ ES).encode
      (runtimeLinkedHashCode initial.toList terminal.toList,
        NativeCompressionCall.code, false, prior,
        callerCode, [], target)).length ≤
      worldBound initial terminal prior callerCode
        (PacketResponseGrowth.size (nativeWorldSize prior) stateSize
          (runtimeRawSavedSize prior) start)
        horizon stateIncrement responseCap := by
  have h := nativeWorldCaller_encoded_peak ES stateSize hState initial terminal prior
    callerCode callerOracle
    stateIncrement responseCap hOracle start target horizon elapsed within support
  simp only [nativeWorldCallerEncoding, worldEncoding, worldBound,
    FiniteBitEncoding.prod_encode_length,
    Machine.ConfigurationEncoding.bit, List.length_singleton] at h ⊢
  omega

theorem service_peak {State : Type*} (ES : FiniteBitEncoding State)
    (stateSize : State → Nat) (hState : ∀ state, (ES.encode state).length ≤ stateSize state)
    (initial : Bits n) (terminal : Bits κ) (prior : List (List Bool × List Bool))
    (callerCode : Code) (callerOracle : BitOracle State) (stateIncrement responseCap : Nat)
    (hOracle : ∀ state request result, result ∈ (callerOracle state request).support →
      stateSize result.1 ≤ stateSize state + stateIncrement ∧ result.2.length ≤ responseCap)
    (caller : Machine.Configuration) (state : State) (trace : List (List Bool × List Bool))
    (table : CompressionTable (Bits κ) (Bits n)) (request : WorldInput (Bits κ) (Bits n))
    (result : (Configuration (IdealTable n κ) × Configuration State) × Nat)
    (support : result ∈ ((nativeWorldService initial terminal prior callerCode callerOracle
      caller state trace table request).costed ()).support) :
    ((worldEncoding n κ ES).encode
      (runtimeLinkedHashCode initial.toList terminal.toList,
        NativeCompressionCall.code, false, prior,
        callerCode, [], PacketResponseSource.Control.source result.1.1 result.1.2)).length ≤
      worldBound initial terminal prior callerCode
        (PacketResponseGrowth.size (nativeWorldSize prior) stateSize (runtimeRawSavedSize prior)
          ((nativeWorldService initial terminal prior callerCode callerOracle caller state trace
              table request).entry ()))
        (nativeWorldBudget request + (3 * n + 4)) stateIncrement responseCap := by
  have reached := nativeWorldService_operational initial terminal prior callerCode callerOracle
    caller state trace table request () result support
  rw [nativeWorldService_exit] at reached
  have bounded := (nativeWorldService initial terminal prior callerCode callerOracle
    caller state trace table request).bounded () result support
  rw [nativeWorldService_budget] at bounded
  exact world_peak ES stateSize hState initial terminal prior callerCode callerOracle
    stateIncrement responseCap hOracle _ _ _ result.2 bounded reached

theorem world_polynomial {d k : Nat → Nat} (hd : PolynomiallyBounded d)
    (hk : PolynomiallyBounded k) (initial : ∀ j, Bits (d j)) (terminal : ∀ j, Bits (k j))
    {prior : Nat → List (List Bool × List Bool)} {callerCode : Nat → Code}
    (hp : PolynomiallyBounded (fun j => (ConfigurationEncoding.trace.encode (prior j)).length))
    (hc : PolynomialCode callerCode)
    {start horizon increment response : Nat → Nat} (hs : PolynomiallyBounded start)
    (ht : PolynomiallyBounded horizon) (hg : PolynomiallyBounded increment)
    (hr : PolynomiallyBounded response) :
    PolynomiallyBounded (fun j => worldBound (initial j) (terminal j) (prior j) (callerCode j)
      (start j) (horizon j) (increment j) (response j)) := by
  have linked : PolynomialCode
      (fun j => runtimeLinkedHashCode (initial j).toList (terminal j).toList) :=
    linked_polynomial (by simpa only [Bits.length_toList] using hd)
      (by simpa only [Bits.length_toList] using hk)
  have direct := PolynomialCode.fixed NativeCompressionCall.code
  have entry := entry_polynomial hd hk
  have grow : PolynomiallyBounded (fun j => nativeWorldIncrement (initial j) (terminal j)) := by
    have a := ((linked.addresses.add entry).add hd).add (PolynomiallyBounded.const 3)
    have b := ((direct.addresses.add entry).add hd).add (PolynomiallyBounded.const 3)
    exact PolynomiallyBounded.mono (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (a.add b)
  have data := PacketResponseResources.bitBoundWith_family hc (PolynomialProgram.fixed [])
    nativeWorldComponentBound runtimeRawSavedBound
    (fun _ h => ((((PolynomiallyBounded.const 1024).mul (h.pow 2)).add
      ((PolynomiallyBounded.const 2048).mul h)).add (PolynomiallyBounded.const 1024)).add
      (PolynomiallyBounded.const 1))
    (fun _ h => (((PolynomiallyBounded.const 144).mul (h.pow 2)).add
      ((PolynomiallyBounded.const 372).mul h)).add (PolynomiallyBounded.const 172))
    hs ht (PacketResponseResources.increment_family hc grow PolynomiallyBounded.zero
      PolynomiallyBounded.zero hg hr)
  exact (((((PolynomiallyBounded.const 2).mul linked.encoded).add
    ((PolynomiallyBounded.const 2).mul direct.encoded)).add
      ((PolynomiallyBounded.const 2).mul hp)).add (PolynomiallyBounded.const 6)).add data

end Foundation.Hash.Native.Structured
