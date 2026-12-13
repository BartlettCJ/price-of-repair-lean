import PaperCapacity
import PaperCompiler
import PaperDamage
import PaperExpansion
import PaperFinite
import PaperFreePaths
import PaperTrimming

/-! Statements and axiom dependencies for the result-by-result paper coverage. -/

#check Repair.paper_exact_capacity
#check Repair.FixedReaderStore.toFixedStore
#check Repair.sweep_achievable_with_fixed_reader
#check Repair.maxMessages_eq_one_of_flags_le_budget
#check Sweep.Family.readable_circuit
#check Repair.least_positive_limit_budget
#check Repair.stores_iff_readable
#check Repair.Stores.common_support_bound
#check Repair.firstCut_count
#check Repair.eventually_minNeighbourhood_ratio
#check Repair.neighbourhood_scaled_up_to
#check Repair.first_cut_limsup
#check RepairPacking.simultaneous_trimming
#check Sweep.eventually_address_margins
#check Repair.paper_controlled_toggle
#check Repair.compile_positive
#check Sweep.tagSwap_damage
#check Sweep.doubleSwap_damage
#check RepairCircuits.cube_connected
#check RepairCircuits.isolate_address_swap
#check Sweep.implements_tagSwap
#check Sweep.implements_doubleSwap
#check FaultLayers.changing_one_level
#check Sweep.Shift.grade
#check Sweep.tick
#check Sweep.cleanup
#check Sweep.free_loss_destination_swap
#check Sweep.FreeExchanges.executes
#check Sweep.place_counts
#check Repair.paper_finite_one_hit
#check Repair.readable_at_known_cut
#check Repair.readableFixed_at_cut
#check Repair.readableFixed_of_supports

#print axioms Repair.paper_exact_capacity
#print axioms Repair.FixedReaderStore.toFixedStore
#print axioms Repair.sweep_achievable_with_fixed_reader
#print axioms Repair.maxMessages_eq_one_of_flags_le_budget
#print axioms Sweep.Family.readable_circuit
#print axioms Repair.least_positive_limit_budget
#print axioms Repair.stores_iff_readable
#print axioms Repair.Stores.common_support_bound
#print axioms Repair.firstCut_count
#print axioms Repair.eventually_minNeighbourhood_ratio
#print axioms Repair.neighbourhood_scaled_up_to
#print axioms Repair.first_cut_limsup
#print axioms RepairPacking.simultaneous_trimming
#print axioms Sweep.eventually_address_margins
#print axioms Repair.paper_controlled_toggle
#print axioms Repair.compile_positive
#print axioms Sweep.tagSwap_damage
#print axioms Sweep.doubleSwap_damage
#print axioms RepairCircuits.cube_connected
#print axioms RepairCircuits.isolate_address_swap
#print axioms Sweep.implements_tagSwap
#print axioms Sweep.implements_doubleSwap
#print axioms FaultLayers.changing_one_level
#print axioms Sweep.Shift.grade
#print axioms Sweep.tick
#print axioms Sweep.cleanup
#print axioms Sweep.free_loss_destination_swap
#print axioms Sweep.FreeExchanges.executes
#print axioms Sweep.place_counts
#print axioms Repair.paper_finite_one_hit
#print axioms Repair.readable_at_known_cut
#print axioms Repair.readableFixed_at_cut
#print axioms Repair.readableFixed_of_supports
