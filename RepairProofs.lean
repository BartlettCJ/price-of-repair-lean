import ExactCapacity
import ThirtyTwo
import Threshold
import Readout

/-! Public entry points for the reversible-memory development.
The capacity uses the maximum over all schedules. Its lower construction
uses the same circuit in every interval. -/

#check Repair.exact_capacity
#check Repair.achievable
#check Repair.reset_threshold
#check Repair.CanStore.le_one_of_flags_le_budget
#check Repair.Witness.thirty_two
#check Repair.stores_iff_readable

#print axioms Repair.exact_capacity
#print axioms Repair.achievable
#print axioms Repair.reset_threshold
#print axioms Repair.CanStore.le_one_of_flags_le_budget
#print axioms Repair.Witness.thirty_two
#print axioms Repair.stores_iff_readable
