module

public import Foundation.Hash.Native.Simulator.IdealControl
public import Foundation.Oracle.StructuredCodeStorage

/-!
# Faithful storage for the ideal service

Faithful storage for every runtime component, including the actual
program images, stacks, widths and the concrete (possibly blank-padded)
zippers. No unary Gödel index of a whole program is used.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorIdealService
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type*}
namespace Resources

def frameOf : Control State → Configuration State
  | .start frame _ | .validate frame _ _ _ | .run _ frame | .returned frame _ => frame
  | .move _ state trace input output _ _ =>
      NativeCode.frame state trace { inputTape := input, outputTape := output }

def pending : Control State → List Bool
  | .start _ raw | .validate _ raw _ _ | .move _ _ _ _ _ raw _ | .returned _ raw => raw
  | .run _ _ => []

def buffer : Control State → List Bool
  | .validate _ _ stack _ | .move _ _ _ _ _ _ stack => stack
  | _ => []

def remaining : Control State → Nat
  | .validate _ _ _ count => count
  | _ => 0

private def tag : Control State → Nat
  | .start .. => 0
  | .validate .. => 1
  | .returned .. => 2
  | .run .lookup _ => 3
  | .run .guard _ => 4
  | .run .reconstruct _ => 5
  | .run .hash _ => 6
  | .run .draw _ => 7
  | .run .insert _ => 8
  | .move (.collect .query) .. => 9
  | .move (.collect .target) .. => 10
  | .move (.collect .request) .. => 11
  | .move (.build .query) .. => 12
  | .move (.build .target) .. => 13
  | .move (.build .request) .. => 14
  | .move (.rewind false) .. => 15
  | .move (.rewind true) .. => 16
  | .move (.recover false) .. => 17
  | .move (.recover true) .. => 18
  | .move (.skip false) .. => 19
  | .move (.skip true) .. => 20
  | .move .appendValue .. => 21
  | .move .emit .. => 22
  | .move .reversePacket .. => 23

private def decodeMove : Nat → Action
  | 9 => .collect .query
  | 10 => .collect .target
  | 11 => .collect .request
  | 12 => .build .query
  | 13 => .build .target
  | 14 => .build .request
  | 15 => .rewind false
  | 16 => .rewind true
  | 17 => .recover false
  | 18 => .recover true
  | 19 => .skip false
  | 20 => .skip true
  | 21 => .appendValue
  | 22 => .emit
  | _ => .reversePacket

abbrev Fields (State : Type*) := Nat × Nat × List Bool × List Bool × Configuration State

private def pack (c : Control State) : Fields State :=
  (tag c, remaining c, pending c, buffer c, frameOf c)

private def unpack : Fields State → Control State
  | (0, _, raw, _, frame) => .start frame raw
  | (1, k, raw, stack, frame) => .validate frame raw stack k
  | (2, _, raw, _, frame) => .returned frame raw
  | (3, _, _, _, frame) => .run .lookup frame
  | (4, _, _, _, frame) => .run .guard frame
  | (5, _, _, _, frame) => .run .reconstruct frame
  | (6, _, _, _, frame) => .run .hash frame
  | (7, _, _, _, frame) => .run .draw frame
  | (8, _, _, _, frame) => .run .insert frame
  | (k, _, raw, stack, frame) =>
      match frame.control with
      | .running machine => .move (decodeMove k) frame.state frame.reverseTrace
          machine.inputTape machine.outputTape raw stack
      | _ => .returned frame []

private theorem unpack_pack (c : Control State) : unpack (pack c) = c := by
  cases c with
  | run segment => cases segment <;> rfl
  | move action =>
      cases action <;> first | rfl | cases ‹Destination› <;> rfl | cases ‹Bool› <;> rfl
  | _ => rfl

private theorem tag_bound (c : Control State) : tag c ≤ 23 := by
  unfold tag
  split <;> decide

def fields (E : FiniteBitEncoding State) : FiniteBitEncoding (Fields State) :=
  Machine.ConfigurationEncoding.unary.prod (Machine.ConfigurationEncoding.unary.prod
    (ConfigurationEncoding.bits.prod (ConfigurationEncoding.bits.prod
        (ConfigurationEncoding.frame E))))

@[no_expose] def encoding (E : FiniteBitEncoding State) : FiniteBitEncoding (Control State) :=
  (fields E).retract pack unpack unpack_pack

/-- Logical extent tracks public data and both tapes. The opaque capability
state is accounted for separately in the final bit bound. -/
def extent (c : Control State) : Nat :=
  max (NativePacketComponent.Resources.frameSize (fun _ => 0) (frameOf c))
    (max (remaining c) (max (pending c).length (buffer c).length))

def bitLimit (cap : Nat) := 144 * cap ^ 2 + 378 * cap + 222

theorem encoding_bound (E : FiniteBitEncoding State) (c : Control State) (cap : Nat)
    (h : extent c ≤ cap) (hs : (E.encode (frameOf c).state).length ≤ cap) :
    ((encoding E).encode c).length ≤ bitLimit cap := by
  have hf := NativePacketComponent.Resources.frame_encoding_length E
    (fun state => (E.encode state).length) (fun _ => le_rfl) (frameOf c)
  have hc : NativePacketComponent.Resources.frameSize (fun state =>
    (E.encode state).length) (frameOf c)
      ≤ cap := by
    simp only [extent, NativePacketComponent.Resources.frameSize,
      ControllerExtent.frameExtent] at h ⊢
    omega
  have hp := Nat.pow_le_pow_left hc 2
  have ht := tag_bound c
  simp only [encoding, FiniteBitEncoding.retract_encode_length, fields, pack,
    FiniteBitEncoding.prod_encode_length, Machine.ConfigurationEncoding.unary,
    ConfigurationEncoding.bits, List.length_replicate, id_eq, bitLimit]
  unfold extent at h
  omega

abbrev Programs := List Bool × List Bool × List Code

def images (initial : Bits n) (terminal : Bits κ) : List Code :=
  [image initial terminal .lookup, image initial terminal .guard,
    image initial terminal .reconstruct,
   image initial terminal .hash, image initial terminal .draw, image initial terminal .insert]

def programs (initial : Bits n) (terminal : Bits κ) : Programs :=
  (initial.toList, terminal.toList, images initial terminal)

def programEncoding : FiniteBitEncoding Programs :=
  ConfigurationEncoding.bits.prod (ConfigurationEncoding.bits.prod
    StructuredCodeStorage.codeEncoding.list)

def complete (E : FiniteBitEncoding State) : FiniteBitEncoding (Programs × Control State) :=
  programEncoding.prod (encoding E)

def addresses (initial : Bits n) (terminal : Bits κ) :=
  ((images initial terminal).map EncodedStorage.addressCap).sum

theorem address_le (initial : Bits n) (terminal : Bits κ) (segment : Segment) :
    EncodedStorage.addressCap (image initial terminal segment) ≤ addresses initial terminal := by
  unfold addresses images
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  cases segment <;> omega

theorem image_length (initial : Bits n) (terminal : Bits κ) :
    ((images initial terminal).map List.length).sum = 78 * n + 55 * κ + 271 := by
  simp only [images, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, image,
    lookupProgram_length, guardProgram_length, SimulatorReconstruct.code_length,
    hashProgram, List.length_cons, List.length_nil, SimulatorFreshResponse.code_length,
    SimulatorRememberResponse.code_length]
  omega

private theorem codes_length (codes : List Code) :
    (StructuredCodeStorage.codeEncoding.list.encode codes).length ≤
      20 * (codes.map EncodedStorage.addressCap).sum + 108 * (codes.map List.length).sum +
        4 * codes.length + 1 := by
  induction codes with
  | nil => decide
  | cons code rest ih =>
      have h := StructuredCodeStorage.code_length code
      rw [FiniteBitEncoding.list_encode_cons_length]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

def programLimit (initial : Bits n) (terminal : Bits κ) :=
  2 * n + 2 * κ + 20 * addresses initial terminal + 108 * (78 * n + 55 * κ + 271) + 27

theorem programs_length (initial : Bits n) (terminal : Bits κ) :
    (programEncoding.encode (programs initial terminal)).length ≤
      programLimit initial terminal := by
  have h := codes_length (images initial terminal)
  rw [image_length, show (images initial terminal).length = 6 by rfl] at h
  simp only [programEncoding, programs, FiniteBitEncoding.prod_encode_length,
    ConfigurationEncoding.bits, id_eq, Bits.length_toList, programLimit, addresses]
  omega

end Resources
end Foundation.Hash.Native.SimulatorIdealService
