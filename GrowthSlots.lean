import GrowthSlotsLoss

/-! The two integer capacity inequalities for the one-flip routing construction. -/

namespace RepairPacking

open Filter
open scoped Topology

private theorem exists_slot_slack {a : ℝ} (ha : 1 < a) (ha' : a < 2) :
    ∃ K : ℕ, 1 ≤ K ∧
      1 < a⁻¹ * (1 - ((2 : ℝ) ^ K)⁻¹) * 2 * (1 - ((2 : ℝ) ^ K)⁻¹) ∧
      (a + 1) * (1 - ((2 : ℝ) ^ K)⁻¹) + 2 * ((2 : ℝ) ^ K)⁻¹ * a ^ 2 +
        2 * a⁻¹ * (1 - ((2 : ℝ) ^ K)⁻¹) < 4 := by
  have ht : Tendsto (fun K : ℕ => ((2 : ℝ) ^ K)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
        (show (2 : ℝ)⁻¹ < 1 by norm_num))
  have he := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_zero] at he
  have p₁ := ((he.const_mul a⁻¹).mul_const 2).mul he
  simp only [mul_one] at p₁
  have p₂ := ((he.const_mul (a + 1)).add ((ht.const_mul 2).mul_const (a ^ 2))).add
    (he.const_mul (2 * a⁻¹))
  simp only [mul_one, mul_zero, zero_mul, add_zero] at p₂
  have h0 : 0 < a := by linarith
  have h₁ : 1 < a⁻¹ * 2 := by
    rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul, lt_div_iff₀ h0, one_mul]
    exact ha'
  have h₂ : a + 1 + 2 * a⁻¹ < 4 := by
    rw [inv_eq_one_div, mul_one_div]
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr ha')
    have hkey : (a + 1) * a + 2 < 4 * a := by nlinarith only [hneg]
    have hrewrite : a + 1 + 2 / a = ((a + 1) * a + 2) / a := by
      rw [add_div, mul_div_cancel_right₀ _ h0.ne']
    rw [hrewrite, div_lt_iff₀ h0]
    exact hkey
  exact ((eventually_ge_atTop 1).and ((p₁.eventually_const_lt h₁).and (p₂.eventually_lt_const h₂))).exists

/-- Multiply the normalized inequalities by the cube's ordinary volume and both tag factors. -/
private theorem nat_slots_of_normalized (A B C D L K : ℕ) (hB : 0 < B) (hL : L ≤ A) (hLB : L ≤ B)
    (hpack : 1 ≤ ((A : ℝ) / B - (L : ℝ) / B) * (1 - ((2 : ℝ) ^ K)⁻¹) * 2 * (1 - ((2 : ℝ) ^ K)⁻¹))
    (hroute : ((C : ℝ) / B + 1) * (1 - ((2 : ℝ) ^ K)⁻¹) + 2 * ((2 : ℝ) ^ K)⁻¹ * ((D : ℝ) / B) +
        2 * ((A : ℝ) / B) * (1 - ((2 : ℝ) ^ K)⁻¹) ≤ 4 * (1 - (L : ℝ) / B)) :
    B * 2 ^ K * 2 ^ (K + 1) ≤ (A - L) * (2 ^ K - 1) * 2 * (2 ^ (K + 1) - 2) ∧
      (C + B) * 2 ^ K * (2 ^ (K + 1) - 2) + 4 * D * 2 ^ K +
        2 * A * (2 ^ K - 1) * 2 ^ (K + 1) ≤ 4 * (B - L) * 2 ^ K * 2 ^ (K + 1) := by
  let t := (2 : ℝ) ^ K
  let g := (2 : ℝ) ^ (K + 1)
  have hg : g = 2 * t := by simp [t, g, pow_succ']
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hg0 : 0 < g := by dsimp [g]; positivity
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  let scale := (B : ℝ) * t * g
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hpack' : (B : ℝ) * t * g ≤ ((A : ℝ) - L) * (t - 1) * 2 * (g - 2) := by
    have h := mul_le_mul_of_nonneg_right hpack hscale
    rw [one_mul] at h
    change scale ≤ ((A : ℝ) / B - (L : ℝ) / B) * (1 - t⁻¹) * 2 * (1 - t⁻¹) * scale at h
    calc
      _ ≤ _ := h
      _ = _ := by
        dsimp only [scale]
        rw [hg]
        field_simp [ht0.ne', hb.ne']
        ring
  have hroute' : ((C : ℝ) + B) * t * (g - 2) + 4 * D * t + 2 * A * (t - 1) * g ≤
      4 * ((B : ℝ) - L) * t * g := by
    have h := mul_le_mul_of_nonneg_right hroute hscale
    change (((C : ℝ) / B + 1) * (1 - t⁻¹) + 2 * t⁻¹ * ((D : ℝ) / B) +
      2 * ((A : ℝ) / B) * (1 - t⁻¹)) * scale ≤ 4 * (1 - (L : ℝ) / B) * scale at h
    calc
      _ = _ := by
        dsimp only [scale]
        rw [hg]
        field_simp [ht0.ne', hb.ne']
        ring
      _ ≤ _ := h
      _ = _ := by dsimp only [scale]; field_simp [hb.ne']; ring
  have hpow : 1 ≤ (2 : ℕ) ^ K := Nat.succ_le_of_lt (by positivity)
  have hpow' : 2 ≤ (2 : ℕ) ^ (K + 1) := by rw [pow_succ]; omega
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub hL, Nat.cast_sub hpow, Nat.cast_sub hpow']
    exact hpack'
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast [Nat.cast_sub hLB, Nat.cast_sub hpow, Nat.cast_sub hpow']
    exact hroute'

theorem eventually_one_flip_volume_slots {p R : ℝ} (hp : 1 / 3 < p) (hhalf : p < 1 / 2)
    (hR : 0 < R)
    (hrate : R * Real.log 2 < Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p))) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ m : ℕ in atTop,
      let s := ⌊p * (m : ℝ)⌋₊
      let N : ℕ := 2 ^ ⌊R * (m : ℝ)⌋₊
      ∃ L : ℕ,
        0 < s ∧ L < volume m (s - 1) ∧
        (N - 1) * (volume m (s + 6) * volume m s) ≤ L * 2 ^ m ∧
        volume m s * 2 ^ K * 2 ^ (K + 1) ≤
          (volume m (s - 1) - L) * (2 ^ K - 1) * 2 * (2 ^ (K + 1) - 2) ∧
        (volume m (s + 1) + volume m s) * 2 ^ K * (2 ^ (K + 1) - 2) + 4 * volume m (s + 2) * 2 ^ K +
          2 * volume m (s - 1) * (2 ^ K - 1) * 2 ^ (K + 1) ≤
          4 * (volume m s - L) * 2 ^ K * 2 ^ (K + 1) := by
  let s (m : ℕ) := ⌊p * (m : ℝ)⌋₊
  let N (m : ℕ) := 2 ^ ⌊R * (m : ℝ)⌋₊
  let L (m : ℕ) := integerDeficit m (N m) (s m)
  let a := (1 - p) / p
  have hp0 : 0 < p := by linarith
  have ha : 1 < a := by dsimp [a]; rw [lt_div_iff₀ hp0, one_mul]; linarith
  have ha' : a < 2 := by dsimp [a]; rw [div_lt_iff₀ hp0]; linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨K, hK, hK₁, hK₂⟩ := exists_slot_slack ha ha'
  let e := ((2 : ℝ) ^ K)⁻¹
  have hs : Tendsto (fun m : ℕ => (s m : ℝ) / m) atTop (𝓝 p) := tendsto_nat_floor_mul_div hp0.le
  have hs0 := eventually_pos_of_tendsto_relative_radius hp0 hs
  have hLoss : Tendsto (fun m : ℕ => (L m : ℝ) / volume m (s m)) atTop (𝓝 0) :=
    tendsto_integerDeficit_div_volume hp0 hhalf hR.le hrate hs
  have hMinus : Tendsto (fun m : ℕ => (volume m (s m - 1) : ℝ) / volume m (s m)) atTop (𝓝 a⁻¹) := by
    have h := tendsto_volume_succ_div hp0 hhalf (tendsto_relative_radius_sub hp0 hs 1)
    refine (h.inv₀ ha0.ne').congr' ?_
    filter_upwards [hs0] with m hm
    rw [inv_div, Nat.sub_add_cancel hm]
  have hPlus := tendsto_volume_succ_div hp0 hhalf hs
  have hPlus2 := tendsto_volume_add_div hp0 hhalf hs 2
  have hpack := (((hMinus.sub hLoss).mul_const (1 - e)).mul_const 2).mul_const (1 - e)
  rw [sub_zero] at hpack
  have hroute := (((hPlus.add_const 1).mul_const (1 - e)).add (hPlus2.const_mul (2 * e))).add
    ((hMinus.const_mul 2).mul_const (1 - e))
  have htarget := ((tendsto_const_nhds (x := (1 : ℝ))).sub hLoss).const_mul 4
  simp only [sub_zero, mul_one] at htarget
  refine ⟨K, hK, ?_⟩
  filter_upwards [hs0, hLoss.eventually_lt hMinus (inv_pos.mpr ha0),
    hpack.eventually_const_lt hK₁, hroute.eventually_lt htarget hK₂] with m hm hdeficit hpackm hroutem
  have hvm : 0 < volume m (s m) := by
    exact Finset.card_pos.mpr ⟨zero, mem_ball.mpr (by simp)⟩
  have hvm' : 0 < (volume m (s m) : ℝ) := by exact_mod_cast hvm
  have hLm : L m < volume m (s m - 1) := by
    have hl : (L m : ℝ) < volume m (s m - 1) := (div_lt_div_iff_of_pos_right hvm').mp hdeficit
    exact_mod_cast hl
  have hLB : L m ≤ volume m (s m) := hLm.le.trans (volume_mono (Nat.sub_le _ _))
  have hslots := nat_slots_of_normalized (volume m (s m - 1)) (volume m (s m))
    (volume m (s m + 1)) (volume m (s m + 2)) (L m) K hvm hLm.le hLB hpackm.le hroutem.le
  exact ⟨L m, hm, hLm, integerDeficit_covers m (N m) (s m), hslots.1, hslots.2⟩

end RepairPacking
