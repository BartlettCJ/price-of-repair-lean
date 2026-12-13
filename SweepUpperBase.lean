import GrowthEntropy
import Mathlib.Topology.Order.IntermediateValue

namespace Repair

open Filter Finset Set
open scoped Topology

/-- The first-cut count polynomial for `b` flags and `j` available hits. -/
noncomputable def W (b j : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ range (j + 1), (b.choose i : ℝ) * a ^ (j - i)

theorem continuous_W (b j : ℕ) : Continuous (W b j) := by
  unfold W
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_id.pow _)

theorem W_strictMonoOn (b : ℕ) {r : ℕ} (hr : 0 < r) :
    StrictMonoOn (W b r) (Ici 0) := by
  intro a ha c hc hac
  unfold W
  apply sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hac.le _) (Nat.cast_nonneg _)
  · exact ⟨0, by simp, by simpa using pow_lt_pow_left₀ hac ha hr.ne'⟩

theorem W_mul_pow_le (b : ℕ) {j r : ℕ} {a : ℝ} (hj : j ≤ r) (ha : 0 ≤ a) :
    a ^ (r-j) * W b j a ≤ W b r a := by
  unfold W
  rw [mul_sum]
  have he (i : ℕ) (hi : i ∈ range (j+1)) :
      a ^ (r-j) * ((b.choose i : ℝ) * a ^ (j-i)) = (b.choose i : ℝ) * a ^ (r-i) := by
    have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [mul_left_comm, ← pow_add, show r-j+(j-i) = r-i by omega]
  rw [sum_congr rfl he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => by positivity

private theorem W_one_lt {b r : ℕ} (hb : r < b) : W b r 1 < (2 : ℝ)^b := by
  unfold W
  simp only [one_pow, mul_one, ← Nat.cast_sum]
  exact_mod_cast (show ∑ i ∈ range (r+1), b.choose i < 2^b by
    rw [← Nat.sum_range_choose]
    exact sum_lt_sum_of_subset (range_mono (by omega)) (i := b) (by simp)
      (fun h => by have := mem_range.mp h; omega) (by simp) (fun _ _ _ => Nat.zero_le _))

private theorem exists_sweepAlpha {b r : ℕ} (hr : 0 < r) (hb : r < b) :
    ∃ a : ℝ, 1 < a ∧ W b r a = (2 : ℝ)^b := by
  let c : ℝ := 2^b + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (by positivity)
  have hpow : c ≤ c^r := by
    simpa using (pow_le_pow_right₀ hc (show 1 ≤ r by omega))
  have hw : c^r ≤ W b r c := by
    unfold W
    simpa using (single_le_sum (f := fun i => (b.choose i : ℝ) * c^(r-i))
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hc) _))
      (show 0 ∈ range (r+1) by simp))
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hc (continuous_W b r).continuousOn
    (show (2 : ℝ)^b ∈ Icc (W b r 1) (W b r c) from
      ⟨(W_one_lt hb).le, (le_add_of_nonneg_right zero_le_one).trans (hpow.trans hw)⟩)
  refine ⟨a, lt_of_le_of_ne ha.1 ?_, he⟩
  rintro rfl
  exact (W_one_lt hb).ne he

/-- The first-cut root, when `0 < r < b`. -/
noncomputable def sweepAlpha (b r : ℕ) : ℝ := by
  classical
  exact if h : ∃ a : ℝ, 1 < a ∧ W b r a = (2 : ℝ)^b then h.choose else 1

theorem sweepAlpha_spec {b r : ℕ} (hr : 0 < r) (hb : r < b) :
    1 < sweepAlpha b r ∧ W b r (sweepAlpha b r) = (2 : ℝ)^b := by
  classical
  have h := exists_sweepAlpha hr hb
  rw [sweepAlpha, dif_pos h]
  exact h.choose_spec

theorem sweepAlpha_unique {b r : ℕ} (hr : 0 < r) (hb : r < b) {a : ℝ}
    (ha : 1 < a) (he : W b r a = (2 : ℝ)^b) : a = sweepAlpha b r := by
  obtain ⟨hα, hW⟩ := sweepAlpha_spec hr hb
  exact (W_strictMonoOn b hr).injOn (zero_le_one.trans ha.le) (zero_le_one.trans hα.le)
    (he.trans hW.symm)

theorem W_lt_two_pow_of_lt_alpha {b r : ℕ} (hr : 0 < r) (hb : r < b) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < sweepAlpha b r) : W b r a < (2 : ℝ)^b := by
  obtain ⟨hα,hW⟩ := sweepAlpha_spec hr hb
  rw [← hW]
  exact W_strictMonoOn b hr ha (zero_le_one.trans hα.le) ha'

theorem two_pow_lt_W_of_alpha_lt {b r : ℕ} (hr : 0 < r) (hb : r < b) {a : ℝ}
    (ha : sweepAlpha b r < a) : (2 : ℝ)^b < W b r a := by
  obtain ⟨hα,hW⟩ := sweepAlpha_spec hr hb
  rw [← hW]
  exact W_strictMonoOn b hr (zero_le_one.trans hα.le) (zero_le_one.trans (hα.trans ha).le) ha

/-- One minus binary entropy at a relative radius `p`. -/
noncomputable def sweepRate (p : ℝ) : ℝ :=
  1 + (p * Real.log p + (1-p) * Real.log (1-p)) / Real.log 2

/-- Convert the ratio of consecutive layers to a relative radius. -/
noncomputable def sweepRadius (a : ℝ) : ℝ := 1/(1+a)

theorem sweepRadius_mem {a : ℝ} (ha : 1 < a) :
    0 < sweepRadius a ∧ sweepRadius a < 1/2 := by
  have h : 0 < 1+a := by linarith
  exact ⟨div_pos zero_lt_one h, (div_lt_iff₀ h).mpr (by linarith)⟩

theorem sweepRadius_ratio {a : ℝ} (ha : 0 ≤ a) :
    (1-sweepRadius a) / sweepRadius a = a := by
  unfold sweepRadius
  field_simp

theorem sweepRate_pos {p : ℝ} (hp : 0 < p) (hh : p < 1/2) : 0 < sweepRate p := by
  have hq : 0 < 1-p := by linarith
  have hx : 0 < (1/2 : ℝ)/p := by positivity
  have hy : 0 < (1/2 : ℝ)/(1-p) := by positivity
  have hx' : (1/2 : ℝ)/p ≠ 1 := by
    have h : 1 < (1/2 : ℝ)/p := (lt_div_iff₀ hp).mpr (by linarith)
    exact h.ne'
  have hxl := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hx hx') hp
  have hyl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hq.le
  have hxsum : p * ((1/2 : ℝ)/p - 1) = 1/2-p := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
  have hysum : (1-p) * ((1/2 : ℝ)/(1-p) - 1) = 1/2-(1-p) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hq.ne']
  have hlog : Real.log (1/2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  rw [hxsum, Real.log_div (by norm_num) hp.ne', hlog] at hxl
  rw [hysum, Real.log_div (by norm_num) hq.ne', hlog] at hyl
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := p * Real.log p + (1-p) * Real.log (1-p)
  unfold sweepRate
  change 0 < 1 + t / Real.log 2
  rw [← div_self hl.ne', ← add_div]
  exact div_pos (by dsimp [t]; linarith only [hxl, hyl]) hl

theorem sweepRate_mul_log_two (p : ℝ) : sweepRate p * Real.log 2 =
    Real.log 2 + (p * Real.log p + (1-p) * Real.log (1-p)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold sweepRate
  rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul]

theorem continuousAt_sweepRate {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ContinuousAt sweepRate p := by
  have h : ContinuousAt (fun x : ℝ => 1-x) p := continuousAt_const.sub continuousAt_id
  exact continuousAt_const.add (((continuousAt_id.mul (continuousAt_id.log hp.ne')).add
    (h.mul (h.log (sub_pos.mpr hp').ne'))).div_const _)

theorem continuousAt_sweepRate_radius {a : ℝ} (ha : 1 < a) :
    ContinuousAt (fun x => sweepRate (sweepRadius x)) a := by
  obtain ⟨hp, hh⟩ := sweepRadius_mem ha
  exact (continuousAt_sweepRate hp (by linarith)).comp
    (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith))

/-- The candidate capacity as a rate per physical wire. -/
noncomputable def sweepCapacity (b r : ℕ) : ℝ := sweepRate (sweepRadius (sweepAlpha b r))

theorem sweepCapacity_pos {b r : ℕ} (hr : 0 < r) (hb : r < b) : 0 < sweepCapacity b r := by
  obtain ⟨hp, hh⟩ := sweepRadius_mem (sweepAlpha_spec hr hb).1
  exact sweepRate_pos hp hh

theorem select_sweep_rate {b r : ℕ} (hr : 0 < r) (hb : r < b) (ε : ℝ) (hε : 0 < ε) :
    ∃ a p R : ℝ, 1 < a ∧ a < sweepAlpha b r ∧ p = 1/(1+a) ∧ 0 < p ∧ p < 1/2 ∧
      0 < R ∧ sweepCapacity b r - ε < R ∧
      R * Real.log 2 < Real.log 2 + (p * Real.log p + (1-p) * Real.log (1-p)) := by
  let α := sweepAlpha b r
  have hα : 1 < α := (sweepAlpha_spec hr hb).1
  obtain ⟨R, hR, hcap⟩ := exists_between (show max 0 (sweepCapacity b r-ε) < sweepCapacity b r from
    max_lt (sweepCapacity_pos hr hb) (sub_lt_self _ hε))
  obtain ⟨hpos, hlo⟩ := max_lt_iff.mp hR
  have hnear : ∀ᶠ a in 𝓝 α, R < sweepRate (sweepRadius a) :=
    (continuousAt_sweepRate_radius hα).tendsto.eventually (lt_mem_nhds hcap)
  have hleft : ∀ᶠ a in 𝓝[<] α, R < sweepRate (sweepRadius a) ∧ 1 < a :=
    (hnear.and (lt_mem_nhds hα)).filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ⟨hR', ha⟩, haα⟩ := (hleft.and self_mem_nhdsWithin).exists
  obtain ⟨hp, hh⟩ := sweepRadius_mem ha
  refine ⟨a, sweepRadius a, R, ha, haα, rfl, hp, hh, hpos, hlo, ?_⟩
  rw [← sweepRate_mul_log_two (sweepRadius a)]
  exact mul_lt_mul_of_pos_right hR' (Real.log_pos (by norm_num))

end Repair
