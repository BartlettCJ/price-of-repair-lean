import CapacityUpper
import Mathlib.Algebra.Order.Floor.Ring

namespace Repair
open Filter
open scoped Topology

/-- A block of m data coordinates and a fixed overhead still carries rate R. -/
theorem eventual_rate {R a : ℝ} (ha : a < R) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, a < rate (m+c) (2^⌊R * (m:ℝ)⌋₊) := by
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨t,ht⟩ := exists_nat_gt ((1 + a * c) / (R-a))
  filter_upwards [eventually_ge_atTop t, eventually_gt_atTop (0:ℕ)] with m h hm
  have lt : (1 + a * (c:ℝ)) / (R-a) < m :=
    ht.trans_le (by exact_mod_cast h)
  have aux := (div_lt_iff₀ (sub_pos.mpr ha)).mp lt
  have bound : a * ((m:ℝ)+c) < ⌊R * (m:ℝ)⌋₊ := by
    linarith only [aux, Nat.lt_floor_add_one (R * (m:ℝ))]
  unfold rate
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add]
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right bound lg

theorem extendWidths {R a : ℝ} {b r c : ℕ} (ha : a < R)
    (h : ∀ᶠ m : ℕ in atTop, FixedStore (m+c) b r (2^⌊R * (m:ℝ)⌋₊)) :
    ∀ᶠ n : ℕ in atTop, ∃ M, FixedStore n b r M ∧ a < rate n M := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 (h.and (eventual_rate ha c))
  filter_upwards [eventually_ge_atTop (t+c)] with n hn
  have k := ht (n-c) (by omega)
  rw [Nat.sub_add_cancel (by omega : c ≤ n)] at k
  exact ⟨_,k⟩

theorem select_rate (ε : ℝ) (he : 0 < ε) :
    ∃ p R : ℝ, 1/3 < p ∧ p < 1/2 ∧ 0 < R ∧ capacity - ε < R ∧
      R * Real.log 2 < Real.log 2 + (p * Real.log p + (1-p) * Real.log (1-p)) := by
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R,hR,hcap⟩ := exists_between (show max 0 (capacity-ε) < capacity from
    max_lt capacity_pos (sub_lt_self _ he))
  obtain ⟨r0,low⟩ := max_lt_iff.mp hR
  let f := fun p : ℝ => Real.log 2 + (p * Real.log p + (1-p) * Real.log (1-p))
  have hc : R * Real.log 2 < f (1/3) := by
    have aux := mul_lt_mul_of_pos_right hcap lg
    unfold capacity at aux
    rw [add_mul,div_mul_cancel₀ _ lg.ne', one_mul] at aux
    exact aux
  have con : ContinuousAt f (1/3) := by
    have u : ContinuousAt (fun p : ℝ => 1 - p) (1/3) := continuousAt_const.sub continuousAt_id
    exact continuousAt_const.add ((continuousAt_id.mul
      (continuousAt_id.log (by norm_num))).add (u.mul (u.log (by norm_num))))
  have near : ∀ᶠ p in 𝓝 (1/3:ℝ), R * Real.log 2 < f p := con.tendsto.eventually (lt_mem_nhds hc)
  have right : ∀ᶠ p in 𝓝[>] (1/3:ℝ), R * Real.log 2 < f p ∧ p < 1/2 :=
    (near.and (gt_mem_nhds (by norm_num : (1/3:ℝ) < 1/2))).filter_mono nhdsWithin_le_nhds
  obtain ⟨p,⟨h,q⟩,b⟩ := (right.and self_mem_nhdsWithin).exists
  exact ⟨p,R,b,q,r0,low,h⟩

end Repair
