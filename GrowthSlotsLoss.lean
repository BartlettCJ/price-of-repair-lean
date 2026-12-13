import GrowthEntropy
import GrowthRatio
import PackingLayers
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.GCongr

/-! The integer number of places budgeted for loss in each private ball. -/

namespace RepairPacking

open Filter Finset
open scoped Topology

theorem tendsto_nat_floor_mul_div {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (⌊x * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 x) := by
  have hlow := (tendsto_const_nhds (x := x)).sub (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [sub_zero] at hlow
  refine hlow.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hn').2
    rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [Nat.lt_floor_add_one (x * (n : ℝ))]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hn').mpr (Nat.floor_le (mul_nonneg hx hn'.le))

theorem eventually_pos_of_tendsto_relative_radius {radius : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hr : Tendsto (fun m : ℕ => (radius m : ℝ) / m) atTop (𝓝 p)) :
    ∀ᶠ m : ℕ in atTop, 0 < radius m := by
  filter_upwards [hr.eventually_const_lt hp] with m hm
  by_contra h
  have hz : radius m = 0 := by omega
  simp [hz] at hm

private theorem vol_pos (m s : ℕ) : 0 < (volume m s : ℝ) := by
  have h : 0 < volume m s := card_pos.mpr ⟨zero, mem_ball.mpr (by simp)⟩
  exact_mod_cast h

private theorem reciprocal_volume {radius : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hr : Tendsto (fun m : ℕ => (radius m : ℝ) / m) atTop (𝓝 p)) :
    Tendsto (fun m : ℕ => (1 : ℝ) / volume m (radius m)) atTop (𝓝 0) := by
  have hvol : Tendsto (fun m : ℕ => (volume m (radius m) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_pos_of_tendsto_relative_radius hp hr] with m hm
    have hv : volume m 1 = 1 + m := by norm_num [volume_eq_sum_choose, Finset.sum_range_succ]
    have hmono := volume_mono (m := m) hm
    rw [hv] at hmono
    have h : m ≤ volume m (radius m) := by omega
    exact_mod_cast h
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hvol

/-- One more than the integer quotient of the scaled bound for the lost words. -/
def integerDeficit (m N s : ℕ) : ℕ :=
  ((N - 1) * (volume m (s + 6) * volume m s)) / 2 ^ m + 1

theorem integerDeficit_covers (m N s : ℕ) :
    (N - 1) * (volume m (s + 6) * volume m s) ≤ integerDeficit m N s * 2 ^ m := by
  let E := (N - 1) * (volume m (s + 6) * volume m s)
  let Q := 2 ^ m
  have hpos : 0 < Q := by dsimp [Q]; positivity
  have h := Nat.mod_add_div E Q
  have hlt := Nat.mod_lt E hpos
  change E ≤ (E / Q + 1) * Q
  rw [Nat.add_mul, one_mul, Nat.mul_comm (E / Q) Q]
  omega

private theorem tendsto_scaled_rival_count {radius : ℕ → ℕ} {p R : ℝ} (hp : 0 < p)
    (hhalf : p < 1 / 2) (hR : 0 ≤ R)
    (hrate : R * Real.log 2 < Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p)))
    (hr : Tendsto (fun m : ℕ => (radius m : ℝ) / m) atTop (𝓝 p)) :
    Tendsto (fun m : ℕ => (2 : ℝ) ^ ⌊R * (m : ℝ)⌋₊ * (volume m (radius m + 6) : ℝ) / 2 ^ m)
      atTop (𝓝 0) := by
  let f (m : ℕ) := (2 : ℝ) ^ ⌊R * (m : ℝ)⌋₊ * (volume m (radius m + 6) : ℝ) / 2 ^ m
  let c := R * Real.log 2 + (-(p * Real.log p + (1 - p) * Real.log (1 - p))) - Real.log 2
  have hc : c < 0 := by dsimp [c]; linarith
  have hlog : Tendsto (fun m : ℕ => Real.log (f m) / m) atTop (𝓝 c) := by
    have hB := tendsto_log_volume_div hp hhalf (tendsto_relative_radius_add hr 6)
    have hR' := (tendsto_nat_floor_mul_div hR).mul (tendsto_const_nhds (x := Real.log 2))
    refine ((hR'.add hB).sub (tendsto_const_nhds (x := Real.log 2))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hw : 0 < (volume m (radius m + 6) : ℝ) := vol_pos m (radius m + 6)
    change (⌊R * (m : ℝ)⌋₊ : ℝ) / m * Real.log 2 +
      Real.log (volume m (radius m + 6) : ℝ) / m - Real.log 2 = Real.log (f m) / m
    unfold f
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hw.ne',
      Real.log_pow, Real.log_pow]
    field_simp
  have htop : Tendsto (fun m : ℕ => (c / 2) * (m : ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
  have hsmall : Tendsto (fun m : ℕ => Real.log (f m)) atTop atBot := by
    apply tendsto_atBot_mono' atTop _ htop
    filter_upwards [hlog.eventually_lt_const (show c < c / 2 by linarith), eventually_gt_atTop (0 : ℕ)]
      with m h hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    exact ((div_lt_iff₀ hm').mp h).le
  refine (Real.tendsto_exp_atBot.comp hsmall).congr fun m => ?_
  have hf : 0 < f m := div_pos (mul_pos (by positivity) (vol_pos _ _)) (by positivity)
  exact Real.exp_log hf

theorem tendsto_integerDeficit_div_volume {radius : ℕ → ℕ} {p R : ℝ} (hp : 0 < p)
    (hhalf : p < 1 / 2) (hR : 0 ≤ R)
    (hrate : R * Real.log 2 < Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p)))
    (hr : Tendsto (fun m : ℕ => (radius m : ℝ) / m) atTop (𝓝 p)) :
    Tendsto (fun m : ℕ =>
      (integerDeficit m (2 ^ ⌊R * (m : ℝ)⌋₊) (radius m) : ℝ) / (volume m (radius m) : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_scaled_rival_count hp hhalf hR hrate hr).add (reciprocal_volume hp hr)
  rw [zero_add] at h
  refine tendsto_const_nhds.squeeze h (fun _ => by positivity) fun m => ?_
  let s := radius m
  let N : ℕ := 2 ^ ⌊R * (m : ℝ)⌋₊
  let E := (N - 1) * (volume m (s + 6) * volume m s)
  let Q : ℕ := 2 ^ m
  have hQ : 0 < (Q : ℝ) := by dsimp [Q]; positivity
  have hV := vol_pos m s
  have hdiv : (↑(E / Q) : ℝ) ≤ (E : ℝ) / (Q : ℝ) := by
    exact (le_div_iff₀ hQ).2 (by exact_mod_cast Nat.div_mul_le_self E Q)
  change (↑(E / Q + 1) : ℝ) / (volume m s : ℝ) ≤
    (2 : ℝ) ^ ⌊R * (m : ℝ)⌋₊ * (volume m (s + 6) : ℝ) / 2 ^ m + 1 / (volume m s : ℝ)
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((E : ℝ) / (Q : ℝ) + 1) / (volume m s : ℝ) := by gcongr
    _ = (↑(N - 1) : ℝ) * (volume m (s + 6) : ℝ) / (Q : ℝ) + 1 / (volume m s : ℝ) := by
      rw [add_div]
      congr 1
      simp only [E, Nat.cast_mul]
      field_simp
      ring
    _ ≤ _ := by
      have hN : (↑(N - 1) : ℝ) ≤ (2 : ℝ) ^ ⌊R * (m : ℝ)⌋₊ := by exact_mod_cast Nat.sub_le N 1
      simp only [Q, Nat.cast_pow, Nat.cast_ofNat]
      gcongr

end RepairPacking
