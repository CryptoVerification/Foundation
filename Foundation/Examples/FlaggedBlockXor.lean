module

public import Foundation.Machine.FlaggedBlockXor
public import Foundation.Machine.Masking

meta import Foundation.Machine.FlaggedBlockXor
meta import Foundation.Machine.Masking

/-!
# Blockwise XOR with a flag
-/

@[expose] public section

namespace Foundation.Examples.FlaggedBlockXor
open Machine

def run (key message : List Bool) (fuel : Nat) : Option (List Bool) × Nat :=
  let (out, used) := Masking.simulate (.native Machine.FlaggedBlockXor.code) false fuel
    (.running (Machine.FlaggedBlockXor.initial key message))
  match out with
  | .running c => (c.output?, used)
  | _ => (none, used)

/-- info: (some [false, true, true], 80) -/
#guard_msgs in
#eval run [true, false, true] [true, true, false] 80

/-- info: (none, 79) -/
#guard_msgs in
#eval run [true, false, true] [true, true, false] 79

/-- info: (some [], 8) -/
#guard_msgs in
#eval run [] [] 8

end Foundation.Examples.FlaggedBlockXor
