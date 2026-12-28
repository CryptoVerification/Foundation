module

public import Foundation.Machine.OneTimePad
public import Foundation.Machine.Packet
public import Foundation.Machine.PrivateInitialization

/-!
# Private bits from a fixed native sampler

A fixed native bit sampler instantiates private initialization at any width.
The width is marker input data and does not change the finite code.
-/

@[expose] public section

namespace Machine.PrivateBitGeneration
open Foundation (Bits)
open Foundation.Probability TimedExecution

noncomputable def native (width : Nat) : Machine.Procedure Unit (Bits width) :=
  Machine.Procedure.ofFixed OneTimePad.keygen
    (fun _ => Configuration.initial (List.replicate width true))
    (fun _ key => OneTimePad.finish 5 (List.replicate width true) key.toList)
    (fun _ => uniform (Bits width)) (fun _ => 5 * width + 2)
    (fun _ => by
      simpa [OneTimePad.state_initial] using OneTimePad.keygen_typed_run width [] [])

theorem halted (width : Nat) (input : Unit) (key : Bits width) :
    ((native width).execution.exit input key).halted = true := rfl

theorem tape (width : Nat) (input : Unit) (key : Bits width) :
    ((native width).execution.exit input key).outputTape = ResponseExport.endTape key.toList := rfl

/-- Read the first `width` bits of a tape, filling absent bits with `false`. -/
def decode (width : Nat) (tape : Tape) : Bits width :=
  fun index => tape.bits[index.val]?.getD false

theorem decode_eq_of_bits {width : Nat} {tape : Tape} {key : Bits width}
    (h : tape.bits = key.toList) : decode width tape = key := by
  funext index
  simp [decode, h, Bits.toList]

theorem decode_ofPacket (width : Nat) (key : Bits width) :
    decode width (Tape.ofPacket key.toList) = key :=
  decode_eq_of_bits (Tape.bits_ofPacket _)

/-- Decode the sampled key from the output tape of the native procedure. -/
def read (width : Nat) (_ : Unit) (machine : Configuration) : Bits width :=
  decode width machine.outputTape

theorem read_exit (width : Nat) (input : Unit) (key : Bits width) :
    read width input ((native width).execution.exit input key) = key := by
  unfold read
  apply decode_eq_of_bits
  exact OneTimePad.finish_output 5 (List.replicate width true) key.toList

noncomputable def procedure (width : Nat) :=
  PrivateInitialization.procedure (native width) Bits.toList (halted width) (tape width)
    (read width) (read_exit width) (fun _ => width) (fun _ key _ => by simp)

theorem budget (width : Nat) : (procedure width).budget () = 6 * width + 4 := by
  unfold procedure
  rw [PrivateInitialization.budget]
  change (5 * width + 2) + width + 2 = _
  omega

theorem distribution (width : Nat) :
    ((procedure width).costed ()).map (fun result => (procedure width).exit () result.1) =
      (uniform (Bits width)).map (fun key => PrivateInitialization.Control.ready
        (Tape.ofPacket key.toList)) := by
  unfold procedure
  rw [PrivateInitialization.distribution]
  rfl

end Machine.PrivateBitGeneration
