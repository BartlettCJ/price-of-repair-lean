import SweepGrowthData
import SweepGrowthRoom
import SweepUpperBase

/-! Eventual sweep volume at every subcritical radius and rate. -/

namespace Sweep

open RepairPacking Repair Filter Finset
open scoped Topology BigOperators

private theorem volume_pos (m s : ℕ) : 0 < volume m s :=
  Finset.card_pos.mpr ⟨zero, mem_ball.mpr (by simp)⟩

private theorem volume_real_pos (m s : ℕ) : 0 < (volume m s : ℝ) := by
  exact_mod_cast volume_pos m s

theorem eventually_sweep_volume {b r : ℕ} (hr : 0 < r) {a R : ℝ} (ha : 1 < a)
    (hW : W b r a < (2 : ℝ) ^ b) (hR : 0 < R)
    (hrate : let p := 1 / (1 + a)
      R * Real.log 2 < Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p))) :
    ∃ k l q lo hi : ℕ, Sizes r k l q lo hi ∧ ∀ᶠ m : ℕ in atTop,
      ∃ d : Fin (2 ^ ⌊R * (m : ℝ)⌋₊) → Data m b,
        (∀ i, (d i).Valid r) ∧
        (∀ i i', i ≠ i' → Disjoint ((d i).G r) ((d i').G r)) ∧
        ∀ i, (d i).Room r k l q lo hi := by
  let p : ℝ := sweepRadius a
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ⟨hp, hhalf⟩ := sweepRadius_mem ha
  have hratio : (1 - p) / p = a := sweepRadius_ratio ha0.le
  let s (m : ℕ) := ⌊p * (m : ℝ)⌋₊
  let N (m : ℕ) := 2 ^ ⌊R * (m : ℝ)⌋₊
  let V (m : ℕ) := volume m (s m - r)
  let shift := 8 * r - 6
  let deficit (m : ℕ) := integerDeficit m (N m) (s m + shift)
  have hs : Tendsto (fun m : ℕ => (s m : ℝ) / m) atTop (𝓝 p) := tendsto_nat_floor_mul_div hp.le
  have hsr : ∀ᶠ m : ℕ in atTop, r ≤ s m := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((r : ℝ) / p)] with m hm
    apply Nat.le_floor
    exact ((div_le_iff₀ hp).mp hm).trans_eq (mul_comm _ _)
  have hplus (c : ℕ) : Tendsto (fun m : ℕ => (volume m (s m + c) : ℝ) / V m)
      atTop (𝓝 (a ^ (r + c))) := by
    have h := tendsto_volume_add_div hp hhalf (tendsto_relative_radius_sub hp hs r) (r + c)
    rw [hratio] at h
    refine h.congr' ?_
    filter_upwards [hsr] with m hm
    exact congrArg (fun k => (volume m k : ℝ) / V m) (by omega)
  have hminus (j : ℕ) (hj : j ≤ r) : Tendsto (fun m : ℕ => (volume m (s m - (r - j)) : ℝ) / V m)
      atTop (𝓝 (a ^ j)) := by
    have h := tendsto_volume_add_div hp hhalf (tendsto_relative_radius_sub hp hs r) j
    rw [hratio] at h
    refine h.congr' ?_
    filter_upwards [hsr] with m hm
    exact congrArg (fun k => (volume m k : ℝ) / V m) (by omega)
  have hbudget : Tendsto (fun m : ℕ => (deficit m : ℝ) / V m) atTop (𝓝 0) := by
    have ht := (tendsto_integerDeficit_div_volume hp hhalf hR.le hrate
      (tendsto_relative_radius_add hs shift)).mul (hplus shift)
    rw [zero_mul] at ht
    refine ht.congr fun m => ?_
    exact div_mul_div_cancel₀ (volume_real_pos m (s m + shift)).ne'
  have htrim (m : ℕ) : (N m - 1) * (volume m (s m + 8 * r) * volume m (s m)) ≤ deficit m * 2 ^ m := by
    have he : s m + shift + 6 = s m + 8 * r := by dsimp [shift]; omega
    calc
      _ ≤ (N m - 1) * (volume m (s m + 8 * r) * volume m (s m + shift)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (volume_mono (Nat.le_add_right _ _)))
      _ ≤ _ := by simpa only [he] using integerDeficit_covers m (N m) (s m + shift)
  let I (j : ℕ) : ℝ := a ^ r * W b j a
  let F (j : ℕ) : ℝ := (2 : ℝ) ^ b * a ^ j
  -- The outer address region permits every flag word, just like the output region.
  let G (j : ℕ) : ℝ := (2 : ℝ) ^ b * a ^ (r + (r + 2 * j))
  have hIF (j : ℕ) (hj : j ≤ r) : I j < F j := by
    dsimp [I, F]
    rw [show r = (r - j) + j by omega, pow_add]
    calc
      _ = (a ^ (r - j) * W b j a) * a ^ j := by ring
      _ < _ := mul_lt_mul_of_pos_right ((W_mul_pow_le b hj ha0.le).trans_lt hW) (pow_pos ha0 j)
  have hF (j : ℕ) (_ : j ≤ r) : 0 < F j := by dsimp [F]; positivity
  obtain ⟨k, l, q, lo, hi, hsizes, hhi, hslack⟩ := choose_tag_widths r hIF hF (G := G)
  let Ibound (j m : ℕ) : ℝ := (inputBound m b (s m) j : ℝ) / V m
  let Fbound (j m : ℕ) : ℝ := (2 : ℝ) ^ b *
    ((volume m (s m - (r - j)) : ℝ) / V m - (deficit m : ℝ) / V m)
  let Gbound (j m : ℕ) : ℝ := (2 : ℝ) ^ b * ((volume m (s m + (r + 2 * j)) : ℝ) / V m)
  have hIl (j : ℕ) : Tendsto (Ibound j) atTop (𝓝 (I j)) := by
    have ht := tendsto_finset_sum (range (j + 1)) fun u _ => (hplus (j - u)).const_mul (b.choose u : ℝ)
    have he : ∑ u ∈ range (j + 1), (b.choose u : ℝ) * a ^ (r + (j - u)) = I j := by
      simp only [I, W, mul_sum, pow_add]
      exact sum_congr rfl fun u _ => by ring
    rw [he] at ht
    refine ht.congr fun m => ?_
    simp only [Ibound, inputBound, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, ← mul_assoc, sum_mul]
  have hFl (j : ℕ) (hj : j ≤ r) : Tendsto (Fbound j) atTop (𝓝 (F j)) := by
    simpa only [sub_zero] using ((hminus j hj).sub hbudget).const_mul ((2 : ℝ) ^ b)
  have hGl (j : ℕ) : Tendsto (Gbound j) atTop (𝓝 (G j)) := (hplus _).const_mul _
  have hroom : ∀ᶠ m : ℕ in atTop, ∀ j : Fin (r + 1),
      Ibound j m + specialFraction l j * Gbound j m <
        layerFraction lo hi * ordinaryFraction l j * advanceFraction q * Fbound j m ∧
      (J r : ℝ) * specialFraction l j * Gbound j m <
        layerFraction lo hi * ordinaryFraction l j * Fbound j m := by
    apply Filter.eventually_all.mpr
    intro j
    have hj := Nat.le_of_lt_succ j.isLt
    exact ((hIl j).add ((hGl j).const_mul (specialFraction l j)) |>.eventually_lt
      ((hFl j hj).const_mul _) (hslack.move j hj)).and
      ((hGl j).const_mul ((J r : ℝ) * specialFraction l j) |>.eventually_lt
        ((hFl j hj).const_mul _) (hslack.close j hj))
  refine ⟨k, l, q, lo, hi, hsizes, ?_⟩
  filter_upwards [hsr, hbudget.eventually_lt_const zero_lt_one, hroom] with m hsm hsmall hvol
  obtain ⟨centres, hc⟩ := exists_core_card_bound m (N m) (s m) r
  let d (i : Fin (N m)) := fromCentres b centres i (s m) r
  have hv := volume_real_pos m (s m - r)
  have hD : deficit m < V m := by exact_mod_cast (div_lt_one hv).mp hsmall
  have hcore (i : Fin (N m)) (j : ℕ) : volume m (s m - (r - j)) - deficit m ≤
      (core centres i (s m) r j).card := by
    have hh := Nat.le_of_mul_le_mul_right ((hc i j).trans (htrim m)) (by positivity : 0 < (2 : ℕ) ^ m)
    omega
  have hS (i : Fin (N m)) : (core centres i (s m) r r).Nonempty := by
    apply Finset.card_pos.mp
    have hle : V m ≤ volume m (s m - (r - r)) := volume_mono (by omega)
    exact (Nat.sub_pos_of_lt (hD.trans_le hle)).trans_le (hcore i r)
  have hIcard (i : Fin (N m)) (j : ℕ) : (((d i).I j).ncard : ℝ) / V m ≤ Ibound j m := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast fromCentres_input_card) hv.le
  have hFcard (i : Fin (N m)) (j : ℕ) : Fbound j m ≤ (((d i).F j).ncard : ℝ) / V m := by
    have hle : deficit m ≤ volume m (s m - (r - j)) :=
      hD.le.trans (volume_mono (by omega))
    dsimp only [Fbound, d]
    rw [← sub_div, ← Nat.cast_sub hle, ← mul_div_assoc, fromCentres_output_card]
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast Nat.mul_le_mul_left (2 ^ b) (hcore i j)) hv.le
  have hGcard (i : Fin (N m)) (j : ℕ) : (((d i).G j).ncard : ℝ) / V m ≤ Gbound j m := by
    dsimp only [Gbound]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast fromCentres_outer_card) hv.le
  refine ⟨d, fun i => fromCentres_valid hsm (hS i), fun _ _ h => fromCentres_disjoint h, ?_⟩
  intro i
  apply room_of_normalized hhi (volume_pos m _)
  constructor
  · intro j hj
    have h := (hvol ⟨j, Nat.lt_succ_of_le hj⟩).1
    exact (add_le_add (hIcard i j) (mul_le_mul_of_nonneg_left (hGcard i j) (by
      unfold specialFraction; positivity))).trans_lt (h.trans_le (mul_le_mul_of_nonneg_left (hFcard i j) (by
        unfold layerFraction ordinaryFraction advanceFraction; positivity)))
  · intro j hj
    have h := (hvol ⟨j, Nat.lt_succ_of_le hj⟩).2
    exact (mul_le_mul_of_nonneg_left (hGcard i j) (by unfold specialFraction; positivity)).trans_lt
      (h.trans_le (mul_le_mul_of_nonneg_left (hFcard i j) (by
        unfold layerFraction ordinaryFraction; positivity)))

#print axioms eventually_sweep_volume

end Sweep
