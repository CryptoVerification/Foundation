import Foundation.Examples.NativeSimulatorIdealService

-- NativeSimulatorIdealCalls
#print axioms Foundation.Hash.Native.SimulatorIdealService.invoked_of_longer
#print axioms Foundation.Hash.Native.SimulatorIdealService.invocation_packet
#print axioms Foundation.Hash.Native.SimulatorIdealService.canInvoke_iff

-- NativeSimulatorIdealControl
#print axioms Foundation.Hash.Native.SimulatorIdealService.native_except_hash
#print axioms Foundation.Hash.Native.SimulatorIdealService.step_active
#print axioms Foundation.Hash.Native.SimulatorIdealService.step_halted
#print axioms Foundation.Hash.Native.SimulatorIdealService.absorbing

-- NativeSimulatorIdealGrowth
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.oracle_response
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.step_extent
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.eval_extent

-- NativeSimulatorIdealHandler
#print axioms Foundation.Hash.Native.SimulatorIdealService.execution_costed
#print axioms Foundation.Hash.Native.SimulatorIdealService.execution_operational
#print axioms Foundation.Hash.Native.SimulatorIdealService.handler_exact
#print axioms Foundation.Hash.Native.SimulatorIdealService.service_entry
#print axioms Foundation.Hash.Native.SimulatorIdealService.service_semantics
#print axioms Foundation.Hash.Native.SimulatorIdealService.service_costed
#print axioms Foundation.Hash.Native.SimulatorIdealService.waiting_entry
#print axioms Foundation.Hash.Native.SimulatorIdealService.waiting_budget
#print axioms Foundation.Hash.Native.SimulatorIdealService.waiting_semantics
#print axioms Foundation.Hash.Native.SimulatorIdealService.waiting_costed
#print axioms Foundation.Hash.Native.SimulatorIdealService.waiting_operational
#print axioms Foundation.Hash.Native.SimulatorIdealService.waiting_law
#print axioms Foundation.Hash.Native.SimulatorIdealService.waiting_typed

-- NativeSimulatorIdealHistory
#print axioms Foundation.Hash.Native.SimulatorIdealService.Advances.trans
#print axioms Foundation.Hash.Native.SimulatorIdealService.step_account
#print axioms Foundation.Hash.Native.SimulatorIdealService.invocation_iff
#print axioms Foundation.Hash.Native.SimulatorIdealService.eval_advances
#print axioms Foundation.Hash.Native.SimulatorIdealService.specification_calls
#print axioms Foundation.Hash.Native.SimulatorIdealService.intermediate_private

-- NativeSimulatorIdealLookup
#print axioms Foundation.Hash.Native.SimulatorIdealService.lookupProgram_native
#print axioms Foundation.Hash.Native.SimulatorIdealService.lookupProgram_length
#print axioms Foundation.Hash.Native.SimulatorIdealService.lookup_hit
#print axioms Foundation.Hash.Native.SimulatorIdealService.lookup_miss

-- NativeSimulatorIdealMiss
#print axioms Foundation.Hash.Native.SimulatorIdealService.key_head
#print axioms Foundation.Hash.Native.SimulatorIdealService.flagStart_eq
#print axioms Foundation.Hash.Native.SimulatorIdealService.reconstruction_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.accepted_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.miss_settles

-- NativeSimulatorIdealResources
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.initial_bound
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.public_peak
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.peak_with_terminal
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.possible_state
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.completeLimit_mono
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.encoded_peak
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.first_ready

-- NativeSimulatorIdealService
#print axioms Foundation.Hash.Native.SimulatorIdealService.specification_typed
#print axioms Foundation.Hash.Native.SimulatorIdealService.specification_bound
#print axioms Foundation.Hash.Native.SimulatorIdealService.specification_branches
#print axioms Foundation.Hash.Native.SimulatorIdealService.lookup_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.round_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.round_typed
#print axioms Foundation.Hash.Native.SimulatorIdealService.stopped_law
#print axioms Foundation.Hash.Native.SimulatorIdealService.stopped_typed
#print axioms Foundation.Hash.Native.SimulatorIdealService.stopped_support

-- NativeSimulatorIdealStorage
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.encoding_bound
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.address_le
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.image_length
#print axioms Foundation.Hash.Native.SimulatorIdealService.Resources.programs_length

-- NativeSimulatorIdealTransfer
#print axioms Foundation.Hash.Native.SimulatorIdealService.build_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.collect_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.transfer_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.emit_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.reverse_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.export_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.rewind_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.recover_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.skip_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.append_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.frontier_ofBits
#print axioms Foundation.Hash.Native.SimulatorIdealService.retrieve_run

-- NativeSimulatorIdealValidation
#print axioms Foundation.Hash.Native.SimulatorIdealService.parse_rawQuery
#print axioms Foundation.Hash.Native.SimulatorIdealService.parseQuery_sound
#print axioms Foundation.Hash.Native.SimulatorIdealService.packet_of_length
#print axioms Foundation.Hash.Native.SimulatorIdealService.parseQuery_none_iff
#print axioms Foundation.Hash.Native.SimulatorIdealService.malformed_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.ofBits_empty_left
#print axioms Foundation.Hash.Native.SimulatorIdealService.validated_run

-- NativeSimulatorTerminalHashCall
#print axioms Foundation.Hash.Native.SimulatorIdealService.hashRequest_length
#print axioms Foundation.Hash.Native.SimulatorIdealService.bitOracle_request
#print axioms Foundation.Hash.Native.SimulatorIdealService.hash_run
#print axioms Foundation.Hash.Native.SimulatorIdealService.Settles.mono
#print axioms Foundation.Hash.Native.SimulatorIdealService.Settles.done
#print axioms Foundation.Hash.Native.SimulatorIdealService.Settles.one
#print axioms Foundation.Hash.Native.SimulatorIdealService.Settles.pre
#print axioms Foundation.Hash.Native.SimulatorIdealService.Settles.native_map
#print axioms Foundation.Hash.Native.SimulatorIdealService.Settles.native_pure

-- NativeSimulatorTerminalLayout
#print axioms Foundation.Hash.Native.SimulatorIdealService.reconstruct_stored

-- NativeSimulatorTerminalGuardLayout
#print axioms Foundation.Hash.Native.SimulatorIdealService.guardProgram_length
#print axioms Foundation.Hash.Native.SimulatorIdealService.native_halt
#print axioms Foundation.Hash.Native.SimulatorIdealService.guard_accept
#print axioms Foundation.Hash.Native.SimulatorIdealService.guard_reject

-- NativeSimulatorTerminalResponse
#print axioms Foundation.Hash.Native.SimulatorIdealService.retrieve_bound
#print axioms Foundation.Hash.Native.SimulatorIdealService.segment_pure
#print axioms Foundation.Hash.Native.SimulatorIdealService.segment_map
#print axioms Foundation.Hash.Native.SimulatorIdealService.export_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.draw_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.insert_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.failed_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.recovered_settles
#print axioms Foundation.Hash.Native.SimulatorIdealService.successful_settles

-- NativeSimulatorIdealService
#print axioms Foundation.Examples.NativeSimulatorIdealService.duplicate_hit
#print axioms Foundation.Examples.NativeSimulatorIdealService.ordinary_miss
#print axioms Foundation.Examples.NativeSimulatorIdealService.cycle_exhausted
#print axioms Foundation.Examples.NativeSimulatorIdealService.collision_first_predecessor
#print axioms Foundation.Examples.NativeSimulatorIdealService.empty_message
#print axioms Foundation.Examples.NativeSimulatorIdealService.invalid_sentinel
#print axioms Foundation.Examples.NativeSimulatorIdealService.zero_width
