import PackingVolume
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Adjacent Hamming-ball volumes, using geometric bounds for the lower layers. -/

namespace RepairPacking

open Filter Finset
open scoped BigOperators Topology

private noncomputable def layerRatio (n k : ℕ) : ℝ := (k : ℝ) / ((n : ℝ) + 1 - k)

private noncomputable def normalizedVolume (n k : ℕ) : ℝ := (volume n k : ℝ) / n.choose k

private theorem choose_le_volume (n k : ℕ) : n.choose k ≤ volume n k := by
  rw [volume_eq_sum_choose]
  exact single_le_sum (f := fun i => n.choose i) (fun _ _ => Nat.zero_le _) (by simp)

private theorem one_le_normalized {n k : ℕ} (hk : k ≤ n) : 1 ≤ normalizedVolume n k := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [normalizedVolume, le_div_iff₀ hc, one_mul]
  exact_mod_cast choose_le_volume n k

private theorem ratio_nonneg {n k : ℕ} (hk : k ≤ n) : 0 ≤ layerRatio n k := by
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem ratio_mono {n k j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n) :
    layerRatio n k ≤ layerRatio n j := by
  have hk' : (k : ℝ) ≤ j := by exact_mod_cast hkj
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hh : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [layerRatio, layerRatio, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hh (sub_nonneg.mpr hk')]

private theorem volume_succ (n k : ℕ) : volume n (k + 1) = volume n k + n.choose (k + 1) := by
  simp only [volume_eq_sum_choose, sum_range_succ (n := k + 1)]

private theorem real_choose_step {n k : ℕ} (hk : k ≤ n) :
    (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
  rw [← Nat.cast_sub hk]
  exact_mod_cast Nat.choose_succ_right_eq n k

private theorem normalized_step {n k : ℕ} (hk : k < n) :
    normalizedVolume n (k + 1) = 1 + layerRatio n (k + 1) * normalizedVolume n k := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hc' : 0 < (n.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hk' : (k : ℝ) < n := by exact_mod_cast hk
  have hdiff : 0 < ((n : ℝ) - k) := sub_pos.mpr hk'
  unfold normalizedVolume layerRatio
  rw [volume_succ, Nat.cast_add, add_div, div_self hc'.ne', add_comm, Nat.cast_add, Nat.cast_one]
  have he : (n : ℝ) + 1 - ((k : ℝ) + 1) = (n : ℝ) - k := by ring
  rw [he]
  congr 1
  field_simp
  linear_combination -(real_choose_step hk.le) * (volume n k : ℝ)

private theorem normalized_le {n k : ℕ} (hk : k ≤ n) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hr : layerRatio n k ≤ d) : normalizedVolume n k ≤ (1 - d)⁻¹ := by
  have hd' : 0 < 1 - d := sub_pos.mpr hd1
  induction k with
  | zero =>
    have he : normalizedVolume n 0 = 1 := by simp [normalizedVolume, volume_eq_sum_choose]
    rw [he, inv_eq_one_div, le_div_iff₀ hd', one_mul]
    linarith
  | succ k ih =>
    have hkn : k < n := hk
    have hkr : layerRatio n k ≤ d := (ratio_mono (Nat.le_succ k) hk).trans hr
    have hbound := ih hkn.le hkr
    rw [normalized_step hkn]
    calc
      _ ≤ 1 + d * (1 - d)⁻¹ := by
        apply add_le_add_left
        exact mul_le_mul hr hbound ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_normalized hkn.le)) hd0
      _ = _ := by field_simp

private theorem geom_le_normalized {n k d : ℕ} (hdk : d ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ range (d + 1), layerRatio n (k - d) ^ i ≤ normalizedVolume n k := by
  induction d generalizing k with
  | zero => simpa using one_le_normalized hkn
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hk : k < n := hkn
      have hdk' : d ≤ k := by omega
      have h := ih hdk' hk.le
      rw [Nat.succ_sub_succ_eq_sub, normalized_step hk, sum_range_succ']
      simp only [pow_succ', pow_zero, ← mul_sum]
      rw [add_comm (1 : ℝ)]
      apply add_le_add_right
      have hlow : layerRatio n (k - d) ≤ layerRatio n (k + 1) := ratio_mono (by omega) hkn
      exact mul_le_mul hlow h
        (sum_nonneg fun i _ => pow_nonneg (ratio_nonneg (by omega)) i)
        (ratio_nonneg hkn)

private theorem tendsto_const_div_width (c : ℝ) :
    Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem eventually_radius_ge {radius : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hr : Tendsto (fun n : ℕ => (radius n : ℝ) / n) atTop (𝓝 p)) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, d ≤ radius n := by
  filter_upwards [hr.eventually_const_lt (show p / 2 < p by linarith),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop ((d : ℝ) / (p / 2)),
    eventually_gt_atTop 0] with n hp' hn hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have h₁ := (div_lt_iff₀ (show 0 < p / 2 by linarith)).mp hn
  have h₂ := (lt_div_iff₀ hn').mp hp'
  have hd : (d : ℝ) ≤ radius n := by nlinarith
  exact_mod_cast hd

theorem tendsto_relative_radius_sub {radius : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hr : Tendsto (fun n : ℕ => (radius n : ℝ) / n) atTop (𝓝 p)) (d : ℕ) :
    Tendsto (fun n : ℕ => (↑(radius n - d) : ℝ) / n) atTop (𝓝 p) := by
  have h := hr.sub (tendsto_const_div_width d)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_radius_ge hp hr d] with n hn
  rw [Nat.cast_sub hn, sub_div]

theorem tendsto_relative_radius_add {radius : ℕ → ℕ} {p : ℝ}
    (hr : Tendsto (fun n : ℕ => (radius n : ℝ) / n) atTop (𝓝 p)) (d : ℕ) :
    Tendsto (fun n : ℕ => (↑(radius n + d) : ℝ) / n) atTop (𝓝 p) := by
  simpa only [Nat.cast_add, add_div, add_zero] using hr.add (tendsto_const_div_width d)

private theorem tendsto_layerRatio {radius : ℕ → ℕ} {p : ℝ} (h1 : p < 1)
    (hr : Tendsto (fun n : ℕ => (radius n : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => layerRatio n (radius n)) atTop (𝓝 (p / (1 - p))) := by
  have h := hr.div
    ((tendsto_const_nhds.add (tendsto_const_div_width 1)).sub hr) (by simpa using (sub_pos.mpr h1).ne')
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  change (radius n : ℝ) / (n : ℝ) / (1 + 1 / n - (radius n : ℝ) / n) = layerRatio n (radius n)
  rw [show (1 : ℝ) = n / n by exact (div_self hn').symm, ← add_div, ← sub_div,
    div_div_div_cancel_right₀ hn']
  simp [layerRatio, hn']

private theorem tendsto_normalizedVolume {radius : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hr : Tendsto (fun n : ℕ => (radius n : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => normalizedVolume n (radius n)) atTop (𝓝 ((1 - p / (1 - p))⁻¹)) := by
  let z := p / (1 - p)
  have h1 : p < 1 := by linarith
  have hz : 0 ≤ z := div_nonneg hp.le (sub_nonneg.mpr h1.le)
  have hz' : z < 1 := (div_lt_one (sub_pos.mpr h1)).mpr (by linarith)
  have hrad : ∀ᶠ n : ℕ in atTop, radius n ≤ n := by
    filter_upwards [hr.eventually_lt_const h1, eventually_gt_atTop (0 : ℕ)] with n h h0
    have hn : 0 < (n : ℝ) := by exact_mod_cast h0
    have h' : (radius n : ℝ) ≤ n := ((div_lt_one hn).mp h).le
    exact_mod_cast h'
  have hc : Tendsto (fun n : ℕ => layerRatio n (radius n)) atTop (𝓝 z) := tendsto_layerRatio h1 hr
  have hgeom : Tendsto (fun d : ℕ => ∑ i ∈ range (d + 1), z ^ i) atTop (𝓝 ((1 - z)⁻¹)) :=
    ((hasSum_iff_tendsto_nat_of_nonneg (pow_nonneg hz) _).mp (hasSum_geometric_of_lt_one hz hz')).comp
      (tendsto_add_atTop_nat 1)
  change Tendsto _ _ (𝓝 ((1 - z)⁻¹))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨d, hd⟩ := (hgeom.eventually_const_lt ha).exists
    have hc' := tendsto_layerRatio h1 (tendsto_relative_radius_sub hp hr d)
    have hs : Tendsto (fun n : ℕ => ∑ i ∈ range (d + 1), layerRatio n (radius n - d) ^ i)
        atTop (𝓝 (∑ i ∈ range (d + 1), z ^ i)) := tendsto_finset_sum _ fun i _ => hc'.pow i
    filter_upwards [hs.eventually_const_lt hd, hrad, eventually_radius_ge hp hr d] with n hn hn' hd'
    exact hn.trans_le (geom_le_normalized hd' hn')
  · intro a ha
    have hu := (tendsto_const_nhds.sub hc).inv₀ (sub_pos.mpr hz').ne'
    filter_upwards [hu.eventually_lt_const ha, hrad, hc.eventually_lt_const hz'] with n hn hn' hlt
    exact (normalized_le hn' (ratio_nonneg hn') hlt le_rfl).trans_lt hn

theorem tendsto_volume_succ_div {radius : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hr : Tendsto (fun n : ℕ => (radius n : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => (volume n (radius n + 1) : ℝ) / (volume n (radius n) : ℝ)) atTop
      (𝓝 ((1 - p) / p)) := by
  have h1 : p < 1 := by linarith
  have hcoeff : Tendsto (fun n : ℕ => layerRatio n (radius n + 1)) atTop (𝓝 (p / (1 - p))) :=
    tendsto_layerRatio h1 (tendsto_relative_radius_add hr 1)
  have hvol := tendsto_normalizedVolume hp hp' hr
  have hlimpos : 0 < 1 - p / (1 - p) := sub_pos.mpr ((div_lt_one (sub_pos.mpr h1)).mpr (by linarith))
  have hz : p / (1 - p) ≠ 0 := (div_pos hp (sub_pos.mpr h1)).ne'
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((hcoeff.inv₀ hz).div hvol (inv_ne_zero hlimpos.ne'))
  have he : 1 + (p / (1 - p))⁻¹ / (1 - p / (1 - p))⁻¹ = (1 - p) / p := by
    have hmul : (1 - p) / p * (p / (1 - p)) = 1 := by
      field_simp [hp.ne', (sub_pos.mpr h1).ne']
    rw [div_inv_eq_mul, inv_div, mul_sub, mul_one, hmul]
    ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [hr.eventually_lt_const h1, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkn' := (div_lt_one hn').mp h
  have hkn : radius n < n := by exact_mod_cast hkn'
  let k := radius n
  change 1 + (layerRatio n (k + 1))⁻¹ / normalizedVolume n k =
    (volume n (k + 1) : ℝ) / volume n k
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hcv : (n.choose k : ℝ) ≤ volume n k := by exact_mod_cast choose_le_volume n k
  have hv := hc.trans_le hcv
  have hsum : (volume n (k + 1) : ℝ) / volume n k = 1 + (n.choose (k + 1) : ℝ) / volume n k := by
    have hv' : (volume n (k + 1) : ℝ) = (volume n k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast volume_succ n k
    rw [hv', add_div, div_self hv.ne']
  have hratio : (layerRatio n (k + 1))⁻¹ = ((n : ℝ) - k) / ((k : ℝ) + 1) := by
    simp only [layerRatio, Nat.cast_add, Nat.cast_one, inv_div]
    rw [show (n : ℝ) + 1 - ((k : ℝ) + 1) = n - k by ring]
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hchoice : ((n : ℝ) - k) / ((k : ℝ) + 1) * (n.choose k : ℝ) = n.choose (k + 1) := by
    rw [div_mul_eq_mul_div, div_eq_iff hk1.ne']
    exact (mul_comm _ _).trans (real_choose_step hkn.le).symm
  rw [hsum, hratio, normalizedVolume, div_div_eq_mul_div, hchoice]

theorem tendsto_volume_add_div {radius : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hr : Tendsto (fun n : ℕ => (radius n : ℝ) / n) atTop (𝓝 p)) (d : ℕ) :
    Tendsto (fun n : ℕ => (volume n (radius n + d) : ℝ) / (volume n (radius n) : ℝ)) atTop
      (𝓝 (((1 - p) / p) ^ d)) := by
  have hv (n k : ℕ) : (volume n k : ℝ) ≠ 0 := by
    have h : 0 < volume n k := card_pos.mpr ⟨zero, mem_ball.mpr (by simp)⟩
    exact (show 0 < (volume n k : ℝ) by exact_mod_cast h).ne'
  induction d with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [Nat.add_zero, div_self (hv n (radius n))]
  | succ d ih =>
    have hstep := tendsto_volume_succ_div hp hp' (tendsto_relative_radius_add hr d)
    rw [pow_succ']
    refine (hstep.mul ih).congr fun n => ?_
    change (volume n (radius n + d + 1) : ℝ) / (volume n (radius n + d) : ℝ) *
      ((volume n (radius n + d) : ℝ) / (volume n (radius n) : ℝ)) =
        (volume n (radius n + (d + 1)) : ℝ) / (volume n (radius n) : ℝ)
    rw [div_mul_div_cancel₀ (hv n (radius n + d)), Nat.add_assoc]

end RepairPacking
