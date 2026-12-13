import RepairProofs
import SweepExact

/-! Entry points for the complete fixed-budget result and two special cases. -/
namespace Repair
open Filter
open scoped Topology

theorem sweep_two_one : sweepCapacity 2 1 = capacity :=
  tendsto_nhds_unique (sweep_exact_capacity (by decide : 0 < 1) (by decide : 1 < 2)) exact_capacity

theorem sweep_three_two_root : sweepAlpha 3 2 = (Real.sqrt 29 - 3)/2 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 29)
  have h := Real.sqrt_nonneg (29 : ℝ)
  have h5 : (5 : ℝ) < Real.sqrt 29 := by nlinarith
  symm
  apply sweepAlpha_unique (by decide) (by decide) (by linarith)
  norm_num [W,Finset.sum_range_succ,Nat.choose]
  nlinarith

/-- Three flags, two hits, all wires counted. -/
theorem exact_three_two :
    Tendsto (fun n : ℕ => rate n (maxMessages n 3 2)) atTop
      (𝓝 (sweepRate (1 / (1 + (Real.sqrt 29 - 3)/2)))) := by
  simpa only [sweepCapacity,sweepRadius,sweep_three_two_root] using
    sweep_exact_capacity (by decide : 0 < 2) (by decide : 2 < 3)

end Repair

#check Repair.sweepAlpha_spec
#check Repair.sweepAlpha_unique
#check Repair.eventually_rate_lt_sweepCapacity_add
#check Repair.sweep_achievable
#check Repair.sweep_exact_capacity
#check Repair.all_reset_capacity
#check Repair.sweep_two_one
#check Repair.sweep_three_two_root
#check Repair.exact_three_two
#check Sweep.Family.circuit

#print axioms Repair.sweepAlpha_spec
#print axioms Repair.sweepAlpha_unique
#print axioms Repair.eventually_rate_lt_sweepCapacity_add
#print axioms Repair.sweep_achievable
#print axioms Repair.sweep_exact_capacity
#print axioms Repair.all_reset_capacity
#print axioms Repair.sweep_two_one
#print axioms Repair.sweep_three_two_root
#print axioms Repair.exact_three_two
#print axioms Sweep.Family.circuit
#print axioms Repair.exact_capacity
#print axioms Repair.achievable
#print axioms Repair.reset_threshold
#print axioms Repair.CanStore.le_one_of_flags_le_budget
#print axioms Repair.Witness.thirty_two
#print axioms Repair.stores_iff_readable
