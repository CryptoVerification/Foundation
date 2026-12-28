module

public import Foundation.Hash.Native.Simulator.UniformReply
public import Foundation.Symmetric.SecretPrefixMAC.MergeJoint

/-!
# Compression responses after simulator inlining

The compression reply contains the complete lower-level transcript.
Local draws are silent, and a terminal lookup makes a single public hash
call. The signed-message list remains unchanged in all three cases.
-/

public section

namespace Foundation.Symmetric.SecretPrefixMAC.Whole

open CryptoOracle Foundation.Probability Foundation.Hash.Native.SimulatorUniform

theorem merge_compression {κ n : Nat} {State : Type}
    (hash : Oracle (Message κ) (Tag n) State) (key : Key κ)
    (initial : Bits n) (terminal : Bits κ) (table : MergeJoint.Table κ n)
    (state : State) (signed : List (Message κ))
    (query : Foundation.Hash.CompressionInput (Bits κ) (Bits n)) :
    ((mergeProcedure initial terminal table (.inr query)).run (oracle hash key) (state, signed)) =
      (compressionLaw initial terminal hash table state query).map (fun x =>
        (⟨(x.table, x.value), (x.state, signed), x.calls.map (fun c => (Sum.inl c.1, c.2))⟩ :
          Outcome (Request κ) (Tag n) (MergeJoint.Table κ n × Tag n)
            (State × List (Message κ)))) := by
  rw [compressionLaw, Foundation.Hash.compressionSimulator_terminal_eq]
  cases cached : table.lookup query with
  | some value =>
    simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached,
      Program.inline, Program.run, PMF.pure_map, replyFor, callsFor, List.map_nil]
  | none =>
    cases found : Foundation.Hash.terminalMessage initial terminal table query with
    | some message =>
      simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached, found,
        Program.inline, simulatorROMHandler, Program.bind, Program.run, oracle,
        PMF.bind_map, PMF.pure_map, PMF.map_comp, Function.comp_def, replyFor, callsFor,
        List.map_cons, List.map_nil]
      rfl
    | none =>
      simp only [mergeProcedure, Foundation.Hash.simulatorProgram, cached, found,
        Program.inline, simulatorROMHandler, Program.sampleBitsWith_bind, Program.bind,
        Program.sampleBitsWith_run, Program.run, PMF.map_comp, Function.comp_def,
        replyFor, callsFor, List.map_nil]
      rfl

end Foundation.Symmetric.SecretPrefixMAC.Whole
