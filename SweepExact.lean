import SweepCircuit
import SweepGrowth
import SweepUpper
import Attainment

/-! Exact reversible-memory capacity for fixed positive fault budget.
The maximum is over arbitrary schedules. A repeated gate list per width
attains every strictly smaller positive rate at sufficiently large widths. -/
namespace Repair
open Filter
open scoped Topology

variable {b r : ℕ}

theorem sweep_achievable (hr : 0 < r) (hb : r < b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ M, FixedStore n b r M ∧ sweepCapacity b r - ε < rate n M := by
  obtain ⟨a,p,R,ha,halt,rfl,_,_,hR,hlo,hhi⟩ := select_sweep_rate hr hb ε hε
  have hW := W_lt_two_pow_of_lt_alpha hr hb (zero_le_one.trans ha.le) halt
  obtain ⟨k,l,q,lo,hi,sz,h⟩ := Sweep.eventually_sweep_volume hr ha hW hR hhi
  apply extendWidths (c := b+k+l+q+1) hlo
  filter_upwards [h] with m hm
  obtain ⟨d,hv,hd,room⟩ := hm
  exact Sweep.Family.circuit (d := d) ⟨hv,hd⟩ sz room

private theorem sweep_rate_mono (n : ℕ) : Monotone (rate n) := by
  intro A B hAB
  have hlog : Real.log (A : ℝ) ≤ Real.log (B : ℝ) := by
    by_cases ha : A = 0
    · subst A
      rw [Nat.cast_zero, Real.log_zero]
      by_cases hb : B = 0
      · simp [hb]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hAB)
  exact div_le_div_of_nonneg_right hlog
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))

theorem sweep_exact_capacity (hr : 0 < r) (hb : r < b) :
    Tendsto (fun n : ℕ => rate n (maxMessages n b r)) atTop (𝓝 (sweepCapacity b r)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [sweep_achievable hr hb _ (sub_pos.mpr ha)] with n hn
    obtain ⟨M,hM,hm⟩ := hn
    rw [sub_sub_cancel] at hm
    exact hm.trans_le (sweep_rate_mono n hM.canStore.le_maxMessages)
  · intro a ha
    filter_upwards [eventually_maxMessages_rate_lt_sweepCapacity_add hr hb _ (sub_pos.mpr ha)]
      with n hn
    rwa [add_sub_cancel] at hn

/-- All fixed reset budgets, with the zero-rate regime explicit. -/
theorem all_reset_capacity (b : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => rate n (maxMessages n b r)) atTop
      (𝓝 (if r < b then sweepCapacity b r else 0)) := by
  split
  · exact sweep_exact_capacity hr ‹r < b›
  · rename_i h
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with n hn
    have eq := le_antisymm ((canStore_maxMessages (r := r) hn).le_one_of_flags_le_budget hr
      (Nat.le_of_not_lt h)) (fixedStore_one hn).canStore.le_maxMessages
    simp [eq, rate]

end Repair

#print axioms Repair.sweep_achievable
#print axioms Repair.sweep_exact_capacity
#print axioms Repair.all_reset_capacity
