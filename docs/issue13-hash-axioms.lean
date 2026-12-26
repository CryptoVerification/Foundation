import Foundation.Constructions.Hash.NativeIdealWholeExecutionExamples

-- NativeSimulatorUniform
#print axioms Foundation.Hash.Native.SimulatorUniform.uniformStopped_eq
#print axioms Foundation.Hash.Native.SimulatorUniform.uniformCompressionCosted_eq
#print axioms Foundation.Hash.Native.SimulatorUniform.uniformCompression_bound

-- NativeSimulatorUniformControl
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.absorbing
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.readRow_rowBits
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.observe_final

-- NativeSimulatorUniformExtent
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.tick_growth

-- NativeSimulatorUniformLimits
#print axioms Foundation.Hash.Native.SimulatorUniform.uniformTime_mono
#print axioms Foundation.Hash.Native.SimulatorUniform.uniformSpace_mono
#print axioms Foundation.Hash.Native.SimulatorUniform.uniformTime_polynomial
#print axioms Foundation.Hash.Native.SimulatorUniform.uniformSpace_polynomial

-- NativeSimulatorUniformRebuild
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.check_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.rebuild
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.terminal_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.miss_response
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.lookup_response
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.typed_settles

-- NativeSimulatorUniformReply
#print axioms Foundation.Hash.Native.SimulatorUniform.decode_value
#print axioms Foundation.Hash.Native.SimulatorUniform.decode_blocks
#print axioms Foundation.Hash.Native.SimulatorUniform.decode_encode_pair
#print axioms Foundation.Hash.Native.SimulatorUniform.readRecords_table
#print axioms Foundation.Hash.Native.SimulatorUniform.readTable_eq
#print axioms Foundation.Hash.Native.SimulatorUniform.read_rawResponse
#print axioms Foundation.Hash.Native.SimulatorUniform.rawResponse_replyFor
#print axioms Foundation.Hash.Native.SimulatorUniform.compression_raw
#print axioms Foundation.Hash.Native.SimulatorUniform.compressionCosted_eq
#print axioms Foundation.Hash.Native.SimulatorUniform.compression_projection
#print axioms Foundation.Hash.Native.SimulatorUniform.compression_table
#print axioms Foundation.Hash.Native.SimulatorUniform.compression_bound

-- NativeSimulatorUniformResponse
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.response_branches
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.cached_response
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.insert_response
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.local_response
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.read_response
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.call_active
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.hash_response

-- NativeSimulatorUniformScan
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.reversed_eq
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.key_test
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.lookup_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.search_run

-- NativeSimulatorUniformSpace
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.rows_cells
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.cells_bound
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.rows_extent
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.start_extent
#print axioms Foundation.Hash.Native.SimulatorUniform.uniformCompression_space

-- NativeSimulatorUniformTransfer
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.compare_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.digest_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.payload_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.begin_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.emit_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.read_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.draw_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.prepare_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.write_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.prepare_call
#print axioms Foundation.Hash.Native.SimulatorUniform.Stack.prepend_block

-- NativeIdealWholeExecution
#print axioms Foundation.Hash.Native.SimulatorUniform.worldLaw_projection
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.absorbs
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.component_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.component_settles
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.prepare_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.write_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.prepare_call
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.call_active
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.direct
#print axioms Foundation.Hash.Native.SimulatorUniform.Window.settles
#print axioms Foundation.Hash.Native.SimulatorUniform.windowCosted_eq
#print axioms Foundation.Hash.Native.SimulatorUniform.windowCosted_operational
#print axioms Foundation.Hash.Native.SimulatorUniform.windowCosted_bound

-- NativeIdealWholeExecutionAdaptive
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.collect_exit
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.stopped_eq
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.stopped_bound
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.physical_step
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.journal_step
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.adaptive_joint
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.decode_store
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.adaptive_run

-- NativeIdealWholeExecutionExamples
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.Examples.four_rounds
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.Examples.Concrete.implements
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.Examples.Concrete.linked_trace
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.Examples.Concrete.linked_bounds

-- NativeIdealWholeExecutionLink
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.reference_visible
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.linked_joint
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.linked_run
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.linked_resources
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.linked_peak

-- NativeIdealWholeExecutionResources
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.cells_bound
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.tick_growth
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.peak_bound
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.budget_mono
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.peak_mono
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.budget_polynomial
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.peak_polynomial

-- NativeIdealWholeExecutionService
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.extract_exit
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.matches_service
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.retained_bound
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.worldLaw_bounds
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.traffic_bound

-- NativeIdealWholeExecutionUniform
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.unload_exit
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.ready_exit
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.absorbing
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.active_settles
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.read_scratch
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.direct
#print axioms Foundation.Hash.Native.SimulatorUniform.Dual.settles
