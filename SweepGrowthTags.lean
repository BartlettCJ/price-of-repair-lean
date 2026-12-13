import MultiGrowthSlots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-! Cardinalities and limiting fractions of the tag layers used by the sweep. -/

namespace Sweep

open RepairPacking RepairMulti Filter Finset
open scoped Topology BigOperators

theorem weight_ncard (n w : ℕ) : ({x : Word n | weight x = w} : Set _).ncard = n.choose w := by
  rw [← card_layer]
  rw [← Set.ncard_coe_Finset]
  congr 1
  ext x
  simp [weight]

theorem word_ncard (n : ℕ) : (Set.univ : Set (Word n)).ncard = 2 ^ n := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_bool]

noncomputable def specialCount (l j : ℕ) : ℕ := ({y : Word l | weight y < 8 * j} : Set _).ncard

noncomputable def ordinaryCount (l j : ℕ) : ℕ := ({y : Word l | 8 * j ≤ weight y} : Set _).ncard

theorem ordinaryCount_eq (l j : ℕ) : ordinaryCount l j = 2 ^ l - specialCount l j := by
  have he : ({y : Word l | 8 * j ≤ weight y} : Set _) = ({y : Word l | weight y < 8 * j} : Set _)ᶜ := by
    ext y
    simp [not_lt]
  have hs := Set.ncard_add_ncard_compl ({y : Word l | weight y < 8 * j} : Set _)
  rw [← he, ← Set.ncard_univ, word_ncard] at hs
  change specialCount l j + ordinaryCount l j = 2 ^ l at hs
  omega

theorem specialCount_le (l j : ℕ) : specialCount l j ≤ 2 ^ l := by
  rw [← word_ncard]
  exact Set.ncard_le_ncard (Set.subset_univ _)

private theorem volume_le_polynomial (l h : ℕ) : volume l h ≤ (h + 1) * (l + 1) ^ h := by
  rw [volume_eq_sum_choose]
  calc
    _ ≤ ∑ _i ∈ range (h + 1), (l + 1) ^ h := by
      apply sum_le_sum
      intro i hi
      have hh := Nat.le_of_lt_succ (mem_range.mp hi)
      exact (Nat.choose_le_pow l i).trans ((Nat.pow_le_pow_left (by omega) i).trans
        (Nat.pow_le_pow_right (by omega) hh))
    _ = _ := by simp

private theorem tendsto_polynomial_div_pow (h : ℕ) :
    Tendsto (fun l : ℕ => ((l : ℝ) + 1) ^ h / (2 : ℝ) ^ l) atTop (𝓝 0) := by
  have hx := (tendsto_pow_const_mul_const_pow_of_lt_one h (r := (1 : ℝ) / 2)
    (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have ht := hx.const_mul (2 : ℝ)
  rw [mul_zero] at ht
  refine ht.congr fun l => ?_
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_succ (1 / 2 : ℝ), div_pow, one_pow]
  ring

theorem tendsto_special_fraction (j : ℕ) :
    Tendsto (fun l : ℕ => (specialCount l j : ℝ) / (2 : ℝ) ^ l) atTop (𝓝 0) := by
  let h := 8 * j
  have ht := (tendsto_polynomial_div_pow h).const_mul ((h : ℝ) + 1)
  rw [mul_zero] at ht
  apply tendsto_const_nhds.squeeze ht (fun _ => by positivity)
  intro l
  have hc : specialCount l j ≤ volume l h := by
    change specialCount l j ≤ (ball (zero : Word l) h).card
    rw [specialCount, ← Set.ncard_coe_Finset]
    exact Set.ncard_le_ncard fun y hy => mem_ball.mpr (Nat.le_of_lt hy)
  have hbound : (specialCount l j : ℝ) ≤ ((h : ℝ) + 1) * ((l : ℝ) + 1) ^ h := by
    exact_mod_cast hc.trans (volume_le_polynomial l h)
  change (specialCount l j : ℝ) / (2 : ℝ) ^ l ≤
    ((h : ℝ) + 1) * (((l : ℝ) + 1) ^ h / (2 : ℝ) ^ l)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hbound (by positivity)

theorem tendsto_ordinary_fraction (j : ℕ) :
    Tendsto (fun l : ℕ => (ordinaryCount l j : ℝ) / (2 : ℝ) ^ l) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_special_fraction j)
  rw [sub_zero] at h
  refine h.congr fun l => ?_
  rw [ordinaryCount_eq, Nat.cast_sub (specialCount_le _ _), Nat.cast_pow, Nat.cast_ofNat,
    sub_div, div_self (by positivity : (2 : ℝ) ^ l ≠ 0)]

private theorem choose_le_on_lower_half {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ k / 2) :
    k.choose a ≤ k.choose b := by
  induction hab using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih

theorem choose_near_middle {k H w : ℕ} (hk : k = 2 * (k / 2))
    (hw₁ : k / 2 - H ≤ w) (hw₂ : w ≤ k / 2 + H) (hw₃ : w ≤ k) :
    k.choose (k / 2 - H) ≤ k.choose w ∧ k.choose w ≤ k.choose (k / 2) := by
  refine ⟨?_, Nat.choose_le_middle w k⟩
  by_cases hw : w ≤ k / 2
  · exact choose_le_on_lower_half hw₁ hw
  · rw [← Nat.choose_symm hw₃]
    exact choose_le_on_lower_half (by omega) (by omega)

/-- All fixed offsets below the centre have asymptotically the same number of words. -/
theorem tendsto_central_fraction (H : ℕ) :
    Tendsto (fun u : ℕ => ((2 * u).choose (u - H) : ℝ) / (2 * u).choose u) atTop (𝓝 1) := by
  induction H with
  | zero =>
    apply tendsto_const_nhds.congr
    intro u
    have hp : (0 : ℝ) < (2 * u).choose u := by exact_mod_cast Nat.choose_pos (by omega : u ≤ 2 * u)
    rw [Nat.sub_zero, div_self hp.ne']
  | succ H ih =>
    have hw : Tendsto (fun u : ℕ => ((1 : ℝ) - (H : ℝ) / u) / (1 + ((H : ℝ) + 1) / u))
        atTop (𝓝 1) := by
      have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (H : ℝ))
      have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat ((H : ℝ) + 1))
      simp only [sub_zero, add_zero] at h₁ h₂
      simpa only [div_one] using h₁.div h₂ (one_ne_zero : (1 : ℝ) ≠ 0)
    have ht := hw.mul ih
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop H] with u hu
    have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hc : 0 < ((2 * u).choose u : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : u ≤ 2 * u)
    have hden : 0 < (u : ℝ) + H + 1 := by positivity
    have hratio : ((1 : ℝ) - (H : ℝ) / u) / (1 + ((H : ℝ) + 1) / u) =
        ((u : ℝ) - H) / ((u : ℝ) + H + 1) := by
      rw [show (1 : ℝ) = u / u by exact (div_self hu0.ne').symm, ← sub_div, ← add_div,
        div_div_div_cancel_right₀ hu0.ne', add_assoc]
    have he : u - (H + 1) + 1 = u - H := by omega
    have he' : 2 * u - (u - (H + 1)) = u + H + 1 := by omega
    have hs := Nat.choose_succ_right_eq (2 * u) (u - (H + 1))
    rw [he, he'] at hs
    have hs' : ((2 * u).choose (u - H) : ℝ) * ((u : ℝ) - H) =
        ((2 * u).choose (u - (H + 1)) : ℝ) * ((u : ℝ) + H + 1) := by
      rw [← Nat.cast_sub hu.le]
      exact_mod_cast hs
    have hh : ((u : ℝ) - H) / ((u : ℝ) + H + 1) * ((2 * u).choose (u - H) : ℝ) =
        ((2 * u).choose (u - (H + 1)) : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hden.ne', mul_comm ((u : ℝ) - H)]
      exact hs'
    change (1 - (H : ℝ) / u) / (1 + ((H : ℝ) + 1) / u) *
      (((2 * u).choose (u - H) : ℝ) / (2 * u).choose u) = _
    rw [hratio, ← mul_div_assoc, hh]

end Sweep
