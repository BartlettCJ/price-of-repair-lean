import PackingVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Logarithmic growth of a Hamming ball at a fixed relative radius. -/

namespace RepairPacking

open Filter Finset
open scoped BigOperators Topology

private def binomialMass (n : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j)

private theorem mass_nonneg (n j : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    0 ≤ binomialMass n q j := by
  unfold binomialMass
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 _)) (pow_nonneg (sub_nonneg.mpr h1) _)

private theorem mass_step {n j : ℕ} (hj : j < n) (q : ℝ) :
    binomialMass n q (j + 1) * (((j : ℝ) + 1) * (1 - q)) =
      binomialMass n q j * (((n : ℝ) - j) * q) := by
  have h : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (n.choose j : ℝ) * (n - j : ℕ) := by exact_mod_cast Nat.choose_succ_right_eq n j
  rw [Nat.cast_sub hj.le] at h
  unfold binomialMass
  rw [show n - j = n - (j + 1) + 1 by omega, pow_succ q, pow_succ (1 - q)]
  linear_combination h * (q ^ j * q * (1 - q) ^ (n - (j + 1)) * (1 - q))

/-- For `q = k/n`, the binomial mass is maximized at `k`. -/
private theorem mass_le_mode {n k j : ℕ} (hk : 0 < k) (hkn : k < n) (hj : j ≤ n) :
    binomialMass n ((k : ℝ) / n) j ≤ binomialMass n ((k : ℝ) / n) k := by
  let q : ℝ := (k : ℝ) / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans hkn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have h0 : 0 < q := div_pos hk' hn
  have h1 : q < 1 := (div_lt_one hn).2 hkn'
  have hqn : (n : ℝ) * q = k := by
    dsimp [q]
    rw [mul_comm, div_mul_cancel₀ _ hn.ne']
  have hdiff (i : ℕ) : ((n : ℝ) - i) * q - ((i : ℝ) + 1) * (1 - q) = (k : ℝ) - i - 1 + q := by
    calc
      _ = (n : ℝ) * q - i - 1 + q := by ring
      _ = _ := by rw [hqn]
  have hcoef (i : ℕ) : 0 < ((i : ℝ) + 1) * (1 - q) :=
    mul_pos (by positivity) (sub_pos.mpr h1)
  have hinc (i : ℕ) (hi : i < k) : binomialMass n q i ≤ binomialMass n q (i + 1) := by
    have hic : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have hcmp : ((i : ℝ) + 1) * (1 - q) ≤ ((n : ℝ) - i) * q := by linarith [hdiff i]
    apply le_of_mul_le_mul_right _ (hcoef i)
    rw [mass_step (hi.trans hkn)]
    exact mul_le_mul_of_nonneg_left hcmp (mass_nonneg n i h0.le h1.le)
  have hdec (i : ℕ) (hki : k ≤ i) (hi : i < n) :
      binomialMass n q (i + 1) ≤ binomialMass n q i := by
    have hic : (k : ℝ) ≤ i := by exact_mod_cast hki
    have hcmp : ((n : ℝ) - i) * q ≤ ((i : ℝ) + 1) * (1 - q) := by linarith [hdiff i]
    apply le_of_mul_le_mul_right _ (hcoef i)
    rw [mass_step hi]
    exact mul_le_mul_of_nonneg_left hcmp (mass_nonneg n i h0.le h1.le)
  change binomialMass n q j ≤ binomialMass n q k
  rcases le_or_gt j k with hjk | hkj
  · clear hj
    induction hjk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (hinc i hi).trans ih
  · have hright : ∀ (i : ℕ), k ≤ i → i ≤ n → binomialMass n q i ≤ binomialMass n q k := by
      intro i hi
      induction hi with
      | refl => exact fun _ => le_rfl
      | @step i hki ih =>
        intro hin
        exact (hdec i hki (by omega)).trans (ih (by omega))
    exact hright j hkj.le hj

private theorem mass_sum (n : ℕ) (q : ℝ) :
    ∑ j ∈ range (n + 1), binomialMass n q j = 1 := by
  have h := (add_pow q (1 - q) n).symm
  rw [show q + (1 - q) = 1 by ring, one_pow] at h
  rw [← h]
  apply sum_congr rfl
  intro j _
  unfold binomialMass
  ring

private theorem choose_le_ball (n k : ℕ) : n.choose k ≤ volume n k := by
  rw [volume_eq_sum_choose]
  exact single_le_sum (f := fun i => n.choose i) (fun _ _ => Nat.zero_le _) (by simp)

private theorem ball_le_mul_choose {n k : ℕ} (hk : 2 * k ≤ n) :
    volume n k ≤ (n + 1) * n.choose k := by
  have hchoose (j : ℕ) (hj : j ≤ k) : n.choose j ≤ n.choose k := by
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih
  rw [volume_eq_sum_choose]
  calc
    _ ≤ ∑ _j ∈ range (k + 1), n.choose k :=
      sum_le_sum fun j hj => hchoose j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = (k + 1) * n.choose k := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private noncomputable def entropy (q : ℝ) : ℝ := -(q * Real.log q + (1 - q) * Real.log (1 - q))

/-- The logarithmic error is bounded by `log(n+1)/n` on each side. -/
private theorem log_volume_bounds {n k : ℕ} (hk : 0 < k) (hkn : 2 * k ≤ n) :
    entropy ((k : ℝ) / n) - Real.log ((n : ℝ) + 1) / n ≤ Real.log (volume n k : ℝ) / n ∧
      Real.log (volume n k : ℝ) / n ≤ entropy ((k : ℝ) / n) + Real.log ((n : ℝ) + 1) / n := by
  let q : ℝ := (k : ℝ) / n
  have hk' : k < n := by omega
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans hk'
  have h0 : 0 < q := div_pos (by exact_mod_cast hk) hn
  have h1 : 0 < 1 - q := sub_pos.mpr ((div_lt_one hn).mpr (by exact_mod_cast hk'))
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk'.le
  have hm : 0 < binomialMass n q k := by unfold binomialMass; positivity
  have hsum := mass_sum n q
  have htop : binomialMass n q k ≤ 1 := by
    rw [← hsum]
    exact single_le_sum (fun j _ => mass_nonneg n j h0.le (by linarith))
      (mem_range.mpr (hk'.trans (Nat.lt_succ_self _)))
  have hbot : 1 ≤ ((n : ℝ) + 1) * binomialMass n q k := by
    calc
      _ = ∑ j ∈ range (n + 1), binomialMass n q j := hsum.symm
      _ ≤ ∑ _j ∈ range (n + 1), binomialMass n q k :=
        sum_le_sum fun j hj => mass_le_mode hk hk' (Nat.le_of_lt_succ (mem_range.mp hj))
      _ = _ := by simp
  have hlog : Real.log (binomialMass n q k) = Real.log (n.choose k : ℝ) +
      ((k : ℝ) * Real.log q + (↑(n - k) : ℝ) * Real.log (1 - q)) := by
    unfold binomialMass
    rw [Real.log_mul (mul_ne_zero hc.ne' (pow_ne_zero _ h0.ne')) (pow_ne_zero _ h1.ne'),
      Real.log_mul hc.ne' (pow_ne_zero _ h0.ne'), Real.log_pow, Real.log_pow, add_assoc]
  have hlo := Real.log_le_log zero_lt_one hbot
  have hhi := Real.log_le_log hm htop
  rw [Real.log_one, Real.log_mul (by positivity) hm.ne', hlog] at hlo
  rw [Real.log_one, hlog] at hhi
  have hCVol : (n.choose k : ℝ) ≤ volume n k := by exact_mod_cast choose_le_ball n k
  have hVolC : (volume n k : ℝ) ≤ ((n : ℝ) + 1) * (n.choose k : ℝ) := by
    exact_mod_cast ball_le_mul_choose hkn
  have hvolhi := Real.log_le_log (hc.trans_le hCVol) hVolC
  have hvollow := Real.log_le_log hc hCVol
  rw [Real.log_mul (by positivity) hc.ne'] at hvolhi
  have hd : ((k : ℝ) * Real.log q + (↑(n - k) : ℝ) * Real.log (1 - q)) / n =
      q * Real.log q + (1 - q) * Real.log (1 - q) := by
    rw [Nat.cast_sub hk'.le]
    dsimp [q]
    field_simp
  have hlo' : -Real.log ((n : ℝ) + 1) ≤ Real.log (volume n k : ℝ) +
      ((k : ℝ) * Real.log q + (↑(n - k) : ℝ) * Real.log (1 - q)) := by linarith
  have hhi' : Real.log (volume n k : ℝ) +
      ((k : ℝ) * Real.log q + (↑(n - k) : ℝ) * Real.log (1 - q)) ≤ Real.log ((n : ℝ) + 1) := by linarith
  have hlow := div_le_div_of_nonneg_right hlo' hn.le
  have hhigh := div_le_div_of_nonneg_right hhi' hn.le
  simp only [add_div, hd, neg_div] at hlow hhigh
  change entropy q - _ ≤ _ ∧ _ ≤ entropy q + _
  exact ⟨by unfold entropy; linarith, by unfold entropy; linarith⟩

private theorem tendsto_log_succ_div :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)).comp hs
  convert h using 1
  ext n
  simp [Function.comp_def]

theorem tendsto_log_volume_div {radius : ℕ → ℕ} {p : ℝ} (hp : 0 < p) (hhalf : p < 1 / 2)
    (hr : Tendsto (fun n : ℕ => (radius n : ℝ) / n) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ => Real.log (volume n (radius n) : ℝ) / n) atTop
      (𝓝 (-(p * Real.log p + (1 - p) * Real.log (1 - p)))) := by
  let q (n : ℕ) := (radius n : ℝ) / n
  have hq : Tendsto q atTop (𝓝 p) := hr
  have h1p : 1 - p ≠ 0 := by linarith
  have hq' : Tendsto (fun n => 1 - q n) atTop (𝓝 (1 - p)) := tendsto_const_nhds.sub hq
  have he : Tendsto (fun n => entropy (q n)) atTop (𝓝 (entropy p)) :=
    ((hq.mul (hq.log hp.ne')).add (hq'.mul (hq'.log h1p))).neg
  have hb : ∀ᶠ n : ℕ in atTop, 0 < radius n ∧ 2 * radius n ≤ n := by
    filter_upwards [hq.eventually_const_lt hp, hq.eventually_lt_const hhalf, eventually_gt_atTop 0]
      with n hpos hle hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hk : 0 < (radius n : ℝ) := (div_pos_iff_of_pos_right hn').mp hpos
    have hkr : (2 : ℝ) * (radius n : ℝ) ≤ n := by
      have := (div_lt_iff₀ hn').mp hle
      linarith
    exact ⟨by exact_mod_cast hk, by exact_mod_cast hkr⟩
  have hlo := he.sub tendsto_log_succ_div
  have hhi := he.add tendsto_log_succ_div
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  exact hlo.squeeze' hhi (hb.mono fun n h => (log_volume_bounds h.1 h.2).1)
    (hb.mono fun n h => (log_volume_bounds h.1 h.2).2)

end RepairPacking
