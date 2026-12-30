module

import Foundation.CHK
import Foundation.Crypto.Diagram.Normalize
import Foundation.Crypto.Meta.Polygraph.FiniteHybrid
import Foundation.Crypto.Meta.Polygraph.UniformHybrid
import Foundation.Crypto.Semantics.ProcedureInvariant
import Foundation.ElGamal.PrimeOrderLogic
import Foundation.FiatShamir
import Foundation.SQIsign
import Foundation.Logic.Polygraph.FiniteConfluence
import Foundation.Machine.AdvanceInputByOutput
import Foundation.Machine.BlankPadding
import Foundation.Machine.Choose.RangeStatusGate
import Foundation.Machine.Execution
import Foundation.Machine.Generated.EncryptionExactTime
import Foundation.Machine.Packet
import Foundation.Machine.Rejection.ContinuationSemantics
import Foundation.Machine.RetainedCopy
import Foundation.Machine.StructuredCodeEncoding
import Foundation.Machine.Subroutine
import Foundation.Machine.SubroutineSimulation
import Foundation.Machine.TapeMotion
import Foundation.Machine.TapeSwap
import Foundation.Oracle.OneUse.BitInitialization
import Foundation.Oracle.OneUse.XorInvocation
import Foundation.Oracle.Query.Stateless
import Foundation.Symmetric.EncryptThenMAC.ConcreteSecurity
import Foundation.Symmetric.EncryptThenMAC.Polygraph
import Foundation.Symmetric.PRG.Logic
import Foundation.Symmetric.PRG.Polygraph
import Foundation.Symmetric.PRG.Resource
import Foundation.UC

-- Representative end-to-end consequences and the proof transformations
-- that justify preserving or weakening their guarantees.
#print axioms Foundation.Probability.Stoch.two_mul_guessingAdvantage
#print axioms Foundation.Probability.Stoch.guessingAdvantage_eq_zero_iff
#print axioms Foundation.Probability.Query.run_handle
#print axioms Foundation.Probability.Query.Bounded.handle
#print axioms Foundation.Probability.Query.gap_le_monitor
#print axioms UC.Script.run_inline
#print axioms UC.World.exec_eq
#print axioms UC.World.exec_extend
#print axioms UC.World.exec_copy
#print axioms UC.World.exec_seq
#print axioms UC.World.exec_par_right
#print axioms UC.World.exec_par_left
#print axioms UC.World.Near.par
#print axioms UC.World.exec_par_plug
#print axioms UC.World.exec_wrap_plug
#print axioms UC.World.exec_kernel
#print axioms UC.Simulates.of_kernel
#print axioms UC.Simulates.against
#print axioms UC.Simulates.realizes
#print axioms UC.Simulates.trans
#print axioms UC.Simulates.par
#print axioms UC.Simulates.wrap
#print axioms UC.Realizes.dummy
#print axioms UC.Realizes.refl
#print axioms UC.Realizes.trans
#print axioms UC.Realizes.par
#print axioms UC.Realizes.wrap
#print axioms UC.Realizes.compose
#print axioms UC.Realizes.copies
#print axioms UC.Statistical.trans
#print axioms UC.Statistical.par
#print axioms UC.Statistical.wrap
#print axioms UC.Statistical.copies
#print axioms UC.Resource.arrow_iff
#print axioms UC.Resource.parallel
#print axioms UC.Resource.wrap
#print axioms UC.Resource.sessions
#print axioms UC.RealizesIn.dummy
#print axioms UC.RealizesIn.of_simulates
#print axioms UC.RealizesIn.trans
#print axioms UC.RealizesIn.par
#print axioms UC.RealizesIn.wrap
#print axioms UC.Statistical.unrestricted
#print axioms UC.Channel.simulation
#print axioms UC.Channel.secure
#print axioms UC.Channel.statistical
#print axioms CryptoOracle.Program.run_toQuery
#print axioms CryptoOracle.Program.bounded_toQuery_iff
#print axioms INDCCA2.reject
#print axioms INDCCA2.answer
#print axioms INDCCA2.guess_congr
#print axioms INDCCA2.advantage_eq_zero_iff
#print axioms INDCCA2.two_mul_advantage
#print axioms INDCCA2.advantage_le_half
#print axioms INDCCA2.advantage_eq_zero_of_same_message
#print axioms INDCPAAdversary.experiment_toCCA2
#print axioms INDCCA2Adversary.experiment_toCPA
#print axioms INDCCA2.zero_queries_iff
#print axioms INDCCA2.cpa_of_cca2
#print axioms INDCCA2.cpa_bounded
#print axioms INDCCA2.cpa_secure
#print axioms OneTime.reject_replay
#print axioms CHK.correct
#print axioms CHK.run_simulation
#print axioms CHK.toIBE_bounded
#print axioms CHK.before_agree
#print axioms CHK.after_agree
#print axioms CHK.experiment_real
#print axioms CHK.experiment_ideal
#print axioms CHK.experiment_monitored
#print axioms CHK.trial_gap
#print axioms CHK.success_gap
#print axioms CHK.advantage_le
#print axioms CHK.bounded
#print axioms CHK.Preserves.withQueries
#print axioms CHK.boundedOn
#print axioms CHK.secure
#print axioms CHK.PPT.Trace.Depth.intercept
#print axioms CHK.PPT.Code.polynomial
#print axioms CHK.PPT.Code.depth
#print axioms CHK.PPT.Trace.Within.bind
#print axioms CHK.PPT.Implements.bounded
#print axioms CHK.PPT.Implements.intercept
#print axioms CHK.PPT.Implements.runs
#print axioms CHK.PPT.forward_runs
#print axioms CHK.PPT.inspect_runs
#print axioms CHK.PPT.extraction
#print axioms CHK.PPT.signing
#print axioms CHK.PPT.Clock.compile
#print axioms CHK.PPT.Suite.SourceRuns.extraction
#print axioms CHK.PPT.Suite.SourceRuns.signing
#print axioms CHK.PPT.Suite.SourceRuns.queries
#print axioms CHK.PPT.Suite.preserves
#print axioms CHK.PPT.run
#print axioms CHK.PPT.Suite.reduction
#print axioms CHK.PPT.Suite.secure
#print axioms CHK.PPT.Suite.loss
#print axioms CHK.PPT.Suite.bounded
#print axioms CHK.PPT.Suite.witnesses
#print axioms CHK.PPT.answers_oracle
#print axioms CHK.PPT.Source.game_eq
#print axioms CHK.PPT.Legal.reify
#print axioms CHK.PPT.WellFormed.retime
#print axioms CHK.PPT.WellFormed.reify
#print axioms CHK.PPT.Suite.admits_iff
#print axioms CHK.PPT.Suite.reify
#print axioms CHK.PPT.Suite.secure_code
#print axioms CHK.PPT.Suite.bounded_code
#print axioms FiatShamir.Sigma.sign_correct
#print axioms FiatShamir.Sigma.simulated_eq
#print axioms FiatShamir.WHVZK.withHints
#print axioms FiatShamir.ROM.eager_lazy
#print axioms FiatShamir.Sigma.game_eager
#print axioms FiatShamir.Sigma.programming
#print axioms FiatShamir.Sigma.slots
#print axioms FiatShamir.Sigma.forgery_le
#print axioms FiatShamir.Sigma.withHints
#print axioms FiatShamir.Sigma.pair_bound
#print axioms FiatShamir.Sigma.batch
#print axioms FiatShamir.Sigma.hinted_sq
#print axioms FiatShamir.Sigma.bound
#print axioms FiatShamir.secure
#print axioms SQIsign.normalize_neg
#print axioms SQIsign.normalize_idem
#print axioms SQIsign.discriminant
#print axioms SQIsign.Coordinates.elliptic
#print axioms SQIsign.Coordinates.trace
#print axioms SQIsign.Suite.recover_pack
#print axioms SQIsign.Suite.accepts
#print axioms SQIsign.Suite.knowledgeError
#print axioms SQIsign.Suite.sign_correct
#print axioms SQIsign.Suite.play_eq
#print axioms SQIsign.Suite.game_eq
#print axioms SQIsign.Geometry.missing
#print axioms SQIsign.Geometry.hsim_valid
#print axioms SQIsign.Geometry.sound
#print axioms SQIsign.Close.copies
#print axioms SQIsign.Close.point
#print axioms SQIsign.Geometry.hint_close
#print axioms SQIsign.Geometry.simulation_gap
#print axioms SQIsign.Geometry.gap
#print axioms SQIsign.Geometry.spread
#print axioms SQIsign.Encoding.Implements.budget
#print axioms SQIsign.Encoding.bounded
#print axioms SQIsign.challenge_negligible
#print axioms SQIsign.Geometry.bound
#print axioms SQIsign.secure
#print axioms SQIsign.PPT.exact_runs
#print axioms SQIsign.PPT.secure
#print axioms QROM.xor_twice
#print axioms QROM.oracle_twice
#print axioms QROM.read
#print axioms QROM.measurement
#print axioms QROM.Program.score_le
#print axioms QROM.Program.score_fetch
#print axioms SQIsign.Suite.quantumWin_le_one
#print axioms SQIsign.Suite.embed_score
#print axioms SQIsign.Suite.classical_eq
#print axioms SQIsign.Reduction.Run.seq
#print axioms SQIsign.Reduction.Run.pair
#print axioms SQIsign.Reduction.clock_run
#print axioms SQIsign.Reduction.Phase.Spec.run
#print axioms SQIsign.Reduction.Bank.run
#print axioms SQIsign.Reduction.Backend.observer
#print axioms SQIsign.Reduction.Backend.solver
#print axioms SQIsign.Reduction.Compiler.closed
#print axioms QROM.Program.quadratic
#print axioms QROM.Program.reprogram
#print axioms QROM.Program.signer_congr
#print axioms QROM.Program.partition
#print axioms QROM.Program.cuts_le
#print axioms QROM.Program.identify_le
#print axioms QROM.Program.reduction
#print axioms SQIsign.Suite.identification_le_one
#print axioms SQIsign.Suite.quantum_bound
#print axioms SQIsign.quantum_secure
#print axioms SQIsign.Suite.no_query
#print axioms SQIsign.signing_only
#print axioms Foundation.Logic.Polygraph.Composition.Expr.terminating
#print axioms Foundation.Logic.Polygraph.Composition.Expr.confluent
#print axioms Foundation.Logic.Polygraph.Composition.Finite.localJoin
#print axioms Foundation.Logic.Polygraph.Composition.Finite.terminalCoherence
#print axioms Crypto.Diagram.sound
#print axioms Crypto.Diagram.bounded
#print axioms Crypto.Diagram.loss_substitute
#print axioms Crypto.Diagram.runWitnesses_emitted
#print axioms Crypto.Diagram.tree_path
#print axioms Crypto.Diagram.loss_path
#print axioms Crypto.Diagram.witnesses_path
#print axioms Crypto.Diagram.normalizePath
#print axioms CryptoLogic.General.FiniteHybrid.run
#print axioms CryptoLogic.General.FiniteHybrid.loss
#print axioms CryptoLogic.General.FiniteHybrid.bounded
#print axioms CryptoLogic.General.FiniteHybrid.bounded_uniform
#print axioms CryptoLogic.General.FiniteHybrid.secure
#print axioms CryptoLogic.General.FiniteHybrid.witnesses_edges
#print axioms CryptoLogic.General.FiniteHybrid.witnesses_budget
#print axioms CryptoLogic.General.FiniteHybrid.emitted_halts
#print axioms CryptoLogic.General.FiniteHybrid.total_budget
#print axioms CryptoLogic.Polygraph.FiniteHybrid.cell
#print axioms CryptoLogic.Polygraph.FiniteHybrid.bounded
#print axioms CryptoLogic.Polygraph.FiniteHybrid.bounded_zero
#print axioms CryptoLogic.Polygraph.FiniteHybrid.witnesses_emitted
#print axioms CryptoLogic.Polygraph.FiniteHybrid.witnesses_edges
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_bounded
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_negligible
#print axioms CryptoLogic.Polygraph.UniformHybrid.executed_resources
#print axioms Foundation.Symmetric.Generator.reduction_eval
#print axioms Foundation.Symmetric.Generator.Logic.emitted_halts
#print axioms Foundation.Symmetric.Generator.Logic.emitted_output
#print axioms Foundation.Symmetric.Generator.Logic.emitted_realizes
#print axioms Foundation.Symmetric.Generator.Logic.emitted_queries
#print axioms Foundation.Symmetric.Generator.Logic.proof_arrow
#print axioms Foundation.Symmetric.Generator.Logic.twoRun
#print axioms Foundation.Symmetric.Generator.Logic.run
#print axioms Foundation.Symmetric.Generator.Logic.programs
#print axioms Foundation.Symmetric.Generator.Logic.twoLoss
#print axioms Foundation.Symmetric.Generator.Logic.twoBounded
#print axioms Foundation.Symmetric.Generator.Logic.loss
#print axioms Foundation.Symmetric.Generator.Logic.bounded
#print axioms Foundation.Symmetric.Generator.Logic.secure
#print axioms Foundation.Symmetric.Generator.Logic.twoExtract_emitted
#print axioms Foundation.Symmetric.Generator.Logic.extract_emitted
#print axioms Foundation.Symmetric.Generator.Logic.witnesses
#print axioms Foundation.Symmetric.Generator.Logic.twoWitnesses
#print axioms Foundation.Symmetric.Generator.Logic.runWitnesses
#print axioms Foundation.Symmetric.Generator.Polygraph.idealPad_eq
#print axioms Foundation.Symmetric.Generator.Polygraph.occurrences
#print axioms Foundation.Symmetric.Generator.Polygraph.run
#print axioms Foundation.Symmetric.Generator.Polygraph.loss
#print axioms Foundation.Symmetric.Generator.Polygraph.bounded
#print axioms Foundation.Symmetric.Generator.Polygraph.secure
#print axioms Foundation.Symmetric.Generator.Polygraph.runWitnesses_emitted
#print axioms Foundation.Symmetric.Generator.Polygraph.targetWitnesses_eq
#print axioms Foundation.Symmetric.Generator.Polygraph.run_eq_logic
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.code_preserved
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.loss_preserved
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.proof_loss
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.proof_codes
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.witnesses_preserved
#print axioms Foundation.Symmetric.EncryptThenMAC.Polygraph.bounded
#print axioms Foundation.Symmetric.EncryptThenMAC.ConcreteSecurity.source_bound
#print axioms Foundation.Symmetric.EncryptThenMAC.ConcreteSecurity.witness_security
#print axioms ElGamal.Logic.derivation_paths
#print axioms ElGamal.Logic.derivation_selected
#print axioms ElGamal.Logic.programs_run
#print axioms ElGamal.Logic.run
#print axioms ElGamal.Logic.interpreted_premise
#print axioms ElGamal.Logic.derivation_compiler_run
#print axioms ElGamal.Logic.runWitnesses
#print axioms ElGamal.Logic.emitted
#print axioms ElGamal.Logic.loss
#print axioms ElGamal.Logic.bounded_of_ddh
#print axioms ElGamal.Logic.secure_of_ddh
#print axioms ElGamal.Logic.extracted_program
#print axioms ElGamal.Logic.extracted_halts
#print axioms ElGamal.PrimeOrderRepresentation.secureINDCPA_of_secureDDH_logic
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_paths
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_compiler
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_compiler_run
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_programs
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_witnesses
#print axioms ElGamal.PrimeOrderRepresentation.logicDerivation_halts
#print axioms Machine.evalConfigWithin_of_halted
#print axioms Machine.evalConfigWithin_output_of_halted
#print axioms Machine.evalConfigWithin_add_of_halted
#print axioms Machine.Tape.ofPacket_injective
#print axioms Machine.Tape.iterate_moveLeft_ofBits
#print axioms Machine.Program.randomBit_mem_asSubroutine
#print axioms Machine.Program.randomBit_mem_followedBy
#print axioms Machine.Program.randomBit_mem_swapTapes
#print axioms Machine.Tape.ofBits_empty_left
#print axioms Machine.Tape.ofCells_eq_moveRight
#print axioms Machine.Tape.ofPacket_eq_moveRight
#print axioms Machine.Tape.ofPacket_equivalent
#print axioms Machine.Tape.getD_append_none
#print axioms Machine.Tape.getD_append_replicate_none
#print axioms Machine.Tape.getD_drop
#print axioms Machine.Tape.pad_left
#print axioms Machine.Tape.pad_right
#print axioms Machine.Tape.moveRight_ofCells
#print axioms Machine.Tape.moveLeft_ofCells
#print axioms Machine.Tape.iterate_moveRight_ofCells
#print axioms Machine.Tape.iterate_moveLeft_ofCells
#print axioms Machine.Tape.iterate_moveRight_bits
#print axioms Machine.Tape.iterate_moveLeft_bits
#print axioms Machine.AdvanceInputByOutput.runs_cells
#print axioms Machine.AdvanceInputByOutput.runs_bits
#print axioms Machine.StructuredCodeEncoding.instruction_length
#print axioms Machine.StructuredCodeEncoding.program_length
#print axioms Machine.RejectionContinuation.eval_tail
#print axioms Machine.Program.followedBy_first_layout
#print axioms Machine.Program.followedBy_second_layout
#print axioms Machine.Program.followedBy_getElem?_halt
#print axioms Machine.Program.followedBy_length
#print axioms Machine.Program.followedBy_no_randomBit
#print axioms Machine.Step.halt_withSubroutine
#print axioms Machine.Step.halt_followedBy
#print axioms Machine.Step.resumeAt_followedBy
#print axioms Foundation.Probability.TimedExecution.CertifiedDistribution.read_val
#print axioms Machine.ChooseRangeStatusGate.runs_from_compared_layout
#print axioms Machine.TypedNativeComposition.Link.appendEquivalent_firstArrival_fixed_time_of_sources
#print axioms Machine.GeneratedBlockEncryption.arrival_fixed_time
#print axioms Machine.GeneratedBlockEncryption.arrival_time_perfect_secrecy
#print axioms Machine.RetainedCopy.run
#print axioms Machine.RetainedCopy.key_restored
#print axioms Machine.RetainedCopy.key_bits
#print axioms Machine.RetainedCopy.output_bits
#print axioms Machine.RetainedCopy.joint_run
#print axioms Machine.RetainedCopy.reusable_run
#print axioms CryptoOracle.Interactive.OneUseXorResponse.distribution
#print axioms CryptoOracle.Interactive.OneUseXorInvocation.adaptive_resume
#print axioms CryptoOracle.Interactive.OneUseXorInvocation.run
#print axioms CryptoOracle.Interactive.OneUseBitInitialization.key_distribution
#print axioms CryptoOracle.Interactive.OneUseBitInitialization.semantics
