import Capacity
import GrowthEntropy
import Mathlib.Analysis.SpecificLimits.Basic

namespace Repair

open Filter
open scoped Topology

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem capacity_pos : 0 < capacity := by
  have hpow : Real.log ((3 : ℝ)^3) < Real.log ((2 : ℝ)^5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  have hfirst : Real.log (1/3 : ℝ) = -Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hsecond : Real.log (1-1/3 : ℝ) = Real.log 2 - Real.log 3 := by
    rw [show (1-1/3 : ℝ) = 2/3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  unfold capacity
  rw [hfirst, hsecond]
  let a := (1/3 : ℝ) * -Real.log 3 + (1-1/3) * (Real.log 2 - Real.log 3)
  change 0 < 1 + a / Real.log 2
  have hnum : 0 < Real.log 2 + a := by
    dsimp [a]
    norm_num at hpow ⊢
    linarith only [hpow]
  rw [← div_self log_two_pos.ne', ← add_div]
  exact div_pos hnum log_two_pos

/-- Radius at the largest integer threshold guaranteed by `3*k+2 < d`. -/
private def radius (d : ℕ) : ℕ := (d-3)/3

private theorem radius_bounds {d : ℕ} (hd : 3 ≤ d) :
    3 * radius d + 2 < d ∧ d ≤ 3 * radius d + 5 := by
  have hm := Nat.mod_add_div (d-3) 3
  have hr := Nat.mod_lt (d-3) (show 0 < 3 by decide)
  unfold radius
  omega

private theorem tendsto_radius :
    Tendsto (fun d : ℕ => (radius d : ℝ) / d) atTop (𝓝 ((1/3 : ℝ))) := by
  have lo : Tendsto (fun d : ℕ => (1/3 : ℝ) - 2/d) atTop (𝓝 (1/3 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 2)
  refine lo.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with d hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hb : (d : ℝ) ≤ 3*(radius d : ℝ)+5 := by exact_mod_cast (radius_bounds hd).2
    have hcancel : ((2 : ℝ)/d)*d = 2 := div_mul_cancel₀ _ hd'.ne'
    exact (le_div_iff₀ hd').mpr (by rw [sub_mul, hcancel]; linarith)
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with d hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hb : 3*(radius d : ℝ)+2 < d := by exact_mod_cast (radius_bounds hd).1
    exact (div_le_iff₀ hd').mpr (by linarith)

private noncomputable def rateBound (d : ℕ) : ℝ :=
  1 - (Real.log (RepairPacking.volume d (radius d) : ℝ) / d) / Real.log 2

private theorem tendsto_bound : Tendsto rateBound atTop (𝓝 capacity) := by
  have hEntropy := RepairPacking.tendsto_log_volume_div (p := 1/3) (by norm_num) (by norm_num) tendsto_radius
  simpa only [rateBound, capacity, neg_div, sub_neg_eq_add] using
    tendsto_const_nhds.sub (hEntropy.div_const (Real.log 2))

private theorem rate_le_bound_of_pack {d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    (hpack : M * RepairPacking.volume d (radius d) ≤ 2^d) : rate d M ≤ rateBound d := by
  let V := RepairPacking.volume d (radius d)
  have hV : 0 < V := by
    have hEq : V = RepairIso.volume d (radius d + 1) := by
      rw [RepairIso.volume_eq_sum, ← RepairPacking.volume_eq_sum_choose]
    change 1 ≤ V
    calc
      1 = RepairIso.volume d 1 := (RepairIso.volume_one d).symm
      _ ≤ RepairIso.volume d (radius d + 1) := RepairIso.volume_mono d (by omega)
      _ = V := hEq.symm
  have hcast : (M : ℝ) * (V : ℝ) ≤ (2 : ℝ)^d := by exact_mod_cast hpack
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hV' : 0 < (V : ℝ) := by exact_mod_cast hV
  have hlo := Real.log_le_log (mul_pos hM' hV') hcast
  rw [Real.log_mul hM'.ne' hV'.ne', Real.log_pow] at hlo
  have hdiv : Real.log (M : ℝ) / d ≤ Real.log 2 - Real.log (V : ℝ)/d := by
    apply (div_le_iff₀ hd').mpr
    rw [sub_mul, div_mul_cancel₀ _ hd'.ne']
    linarith
  calc
    rate d M = (Real.log (M : ℝ) / d) / Real.log 2 := (div_div ..).symm
    _ ≤ (Real.log 2 - Real.log (V : ℝ)/d) / Real.log 2 :=
      div_le_div_of_nonneg_right hdiv log_two_pos.le
    _ = rateBound d := by rw [sub_div, div_self log_two_pos.ne']; rfl

/-- For every positive error, all sufficiently large widths have rate below
the corresponding upper threshold, uniformly over time-dependent schedules. -/
theorem eventually_rate_lt_capacity_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ M, CanStore n 2 1 M → rate n M < capacity + ε := by
  have hlimit := (tendsto_bound.comp (tendsto_sub_atTop_nat 2)).eventually_lt_const
    (show capacity < capacity + ε by linarith)
  filter_upwards [hlimit, eventually_ge_atTop (5 : ℕ)] with n hn hn5
  intro M hStore
  by_cases hzero : M = 0
  · subst M
    simpa [rate] using add_pos capacity_pos hε
  have hM : 0 < M := Nat.pos_of_ne_zero hzero
  obtain ⟨D, F, fD, fF, d, f, hwidth, hflags, p, hs⟩ := hStore
  letI := fD
  letI := fF
  letI := d
  letI := f
  have hd : Nat.card D = n-2 := by omega
  have hn3 : 3 ≤ n-2 := by omega
  have hk : 3 * radius (n-2) + 2 < Nat.card D := by rw [hd]; exact (radius_bounds hn3).1
  have hpack := hs.card_mul_volume_le (by decide) hflags hk
  have hcard : Nat.card (Fin M) = M := by simp [Nat.card_eq_fintype_card]
  rw [hcard, hd, ← RepairPacking.volume_eq_sum_choose] at hpack
  have hrate : rate n M ≤ rate (n-2) M := by
    have hdim : 0 < (↑(n-2) : ℝ) := by exact_mod_cast (show 0 < n-2 by omega)
    have hdim' : (↑(n-2) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
    have hmsg : 1 ≤ (M : ℝ) := by exact_mod_cast hM
    exact div_le_div_of_nonneg_left (Real.log_nonneg hmsg) (mul_pos hdim log_two_pos)
      (mul_le_mul_of_nonneg_right hdim' log_two_pos.le)
  exact hrate.trans_lt ((rate_le_bound_of_pack (by omega) hM hpack).trans_lt hn)

end Repair

#print axioms Repair.eventually_rate_lt_capacity_add
