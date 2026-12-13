import MultiGrowthSlots

/-! Positive rate gives all of the finite multi-fault routing inequalities. -/

namespace RepairMulti

open RepairPacking Filter
open scoped Topology

private def layersOfCentres {m N : ℕ} (centres : Fin N → Word m) (i : Fin N) (s r : ℕ) :
    Layers m (4 * r + 2) (r + 1) r :=
  ⟨innerLayer centres i s r, outerLayer centres i s r⟩

private theorem layersOfCentres_valid {m N s r : ℕ} {centres : Fin N → Word m} {i : Fin N}
    (hs : 2 * r ≤ s) : (layersOfCentres centres i s r).Valid := by
  refine ⟨fun _ _ => innerLayer_subset_outerLayer,
    fun _ hj => neighbourhood_innerLayer_subset hs hj,
    fun _ _ => neighbourhood_outerLayer_subset,
    ?_, outerLayer_zero.symm, by omega, by omega⟩
  intro j _ x hx y hy
  exact neighbourhood_trimmed_path hx hy

private theorem volume_real_pos (m k : ℕ) : 0 < (volume m k : ℝ) := by
  have h : 0 < volume m k := Finset.card_pos.mpr ⟨zero, mem_ball.mpr (by simp)⟩
  exact_mod_cast h

private theorem nat_slot_bound {B V D P Q : ℕ} (hV : 0 < (V : ℝ)) (hD : D < V)
    (h : (B : ℝ) / V * (P : ℝ) < (1 - (D : ℝ) / V) * (Q : ℝ)) :
    B * P ≤ (V - D) * Q := by
  have hm := mul_lt_mul_of_pos_right h hV
  have e₁ : (B : ℝ) / V * (P : ℝ) * (V : ℝ) = (B : ℝ) * P := by
    field_simp
  have e₂ : (1 - (D : ℝ) / V) * (Q : ℝ) * (V : ℝ) = ((V : ℝ) - D) * Q := by
    field_simp
  rw [e₁, e₂, ← Nat.cast_sub hD.le] at hm
  exact_mod_cast hm.le

theorem eventually_positive_multi_volume (r : ℕ) (hr : 1 ≤ r) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m : ℕ in atTop,
      let N : ℕ := 2 ^ ⌊R * (m : ℝ)⌋₊
      ∃ A : Fin N → Layers m (4 * r + 2) (r + 1) r,
        (∀ i, (A i).Valid) ∧
        (∀ i, ((A i).L 0).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint ((A i).L r) ((A j).L r)) ∧
        ∀ i, ∀ j ≤ r, ((A i).I j).ncard ≤ ((A i).F j).ncard := by
  obtain ⟨p, R, hp, hhalf, hR, hrate, hslots⟩ := exists_multi_volume_parameters r
  let s (m : ℕ) := ⌊p * (m : ℝ)⌋₊
  let N (m : ℕ) : ℕ := 2 ^ ⌊R * (m : ℝ)⌋₊
  let capShift : ℕ := 8 * r - 6
  let L (m : ℕ) := integerDeficit m (N m) (s m + capShift)
  let a := (1 - p) / p
  have hs : Tendsto (fun m : ℕ => (s m : ℝ) / m) atTop (𝓝 p) := tendsto_nat_floor_mul_div hp.le
  have hsr : ∀ᶠ m : ℕ in atTop, 2 * r ≤ s m := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((↑(2 * r) : ℝ) / p)] with m hm
    apply Nat.le_floor
    exact (div_le_iff₀ hp).mp hm |>.trans_eq (mul_comm _ _)
  have hshift (d c : ℕ) (hd : d ≤ 2 * r) :
      Tendsto (fun m : ℕ => (volume m (s m + c) : ℝ) / volume m (s m - d)) atTop (𝓝 (a ^ (d + c))) := by
    have h := tendsto_volume_add_div hp hhalf (tendsto_relative_radius_sub hp hs d) (d + c)
    refine h.congr' ?_
    filter_upwards [hsr] with m hm
    exact congrArg (fun k => (volume m k : ℝ) / volume m (s m - d)) (by omega)
  have hbudget : Tendsto (fun m : ℕ => (L m : ℝ) / volume m (s m + capShift)) atTop (𝓝 0) :=
    tendsto_integerDeficit_div_volume hp hhalf hR.le hrate (tendsto_relative_radius_add hs capShift)
  have htrim (m : ℕ) :
      (N m - 1) * (volume m (s m + 8 * r) * volume m (s m)) ≤ L m * 2 ^ m := by
    have he : s m + capShift + 6 = s m + 8 * r := by dsimp [capShift]; omega
    calc
      _ ≤ (N m - 1) * (volume m (s m + 8 * r) * volume m (s m + capShift)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (volume_mono (Nat.le_add_right _ _)))
      _ ≤ _ := by simpa only [he] using integerDeficit_covers m (N m) (s m + capShift)
  have hlevel (j : ℕ) (hj : j ≤ r) : ∀ᶠ m : ℕ in atTop,
      L m < volume m (s m - 2 * (r - j)) ∧
      volume m (s m + 2 * j) * (slotsI (4 * r + 2) (r + 1) j).ncard ≤
        (volume m (s m - 2 * (r - j)) - L m) * (slotsF (4 * r + 2) (r + 1) j).ncard := by
    let d := 2 * (r - j)
    let I := (slotsI (4 * r + 2) (r + 1) j).ncard
    let F := (slotsF (4 * r + 2) (r + 1) j).ncard
    have hd : d ≤ 2 * r := by dsimp [d]; omega
    have hratio := hshift d (2 * j) hd
    have he : d + 2 * j = 2 * r := by dsimp [d]; omega
    rw [he] at hratio
    have hloss : Tendsto (fun m : ℕ => (L m : ℝ) / volume m (s m - d)) atTop (𝓝 0) := by
      have h := hbudget.mul (hshift d capShift hd)
      rw [zero_mul] at h
      refine h.congr fun m => ?_
      apply div_mul_div_cancel₀
      exact (volume_real_pos m (s m + capShift)).ne'
    have hleft := hratio.mul_const (I : ℝ)
    have hright := ((tendsto_const_nhds (x := (1 : ℝ))).sub hloss).mul_const (F : ℝ)
    simp only [sub_zero, one_mul] at hright
    filter_upwards [hloss.eventually_lt_const zero_lt_one, hleft.eventually_lt hright (hslots j hj)]
      with m hLm hmul
    have hv := volume_real_pos m (s m - d)
    have hD : L m < volume m (s m - d) := by
      have h := (div_lt_one hv).mp hLm
      exact_mod_cast h
    exact ⟨hD, nat_slot_bound hv hD hmul⟩
  have hlevels : ∀ᶠ m : ℕ in atTop, ∀ j ≤ r,
      L m < volume m (s m - 2 * (r - j)) ∧
      volume m (s m + 2 * j) * (slotsI (4 * r + 2) (r + 1) j).ncard ≤
        (volume m (s m - 2 * (r - j)) - L m) * (slotsF (4 * r + 2) (r + 1) j).ncard := by
    have h := Filter.eventually_all.mpr (fun j : Fin (r + 1) => hlevel j (Nat.le_of_lt_succ j.isLt))
    exact h.mono fun m hm j hj => hm ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨R, hR, ?_⟩
  filter_upwards [hsr, hlevels] with m hsm hlev
  obtain ⟨centres, hc⟩ := exists_innerLayer_card_bound m (N m) (s m) r
  let A (i : Fin (N m)) := layersOfCentres centres i (s m) r
  have hinner : ∀ i j, volume m (s m - 2 * (r - j)) - L m ≤ ((A i).K j).card := by
    intro i j
    have h := Nat.le_of_mul_le_mul_right ((hc i j).trans (htrim m)) (by positivity : 0 < (2 : ℕ) ^ m)
    change volume m (s m - 2 * (r - j)) - (innerLayer centres i (s m) r j).card ≤ L m at h
    change _ ≤ (innerLayer centres i (s m) r j).card
    omega
  refine ⟨A, fun _ => layersOfCentres_valid hsm, ?_, fun _ _ hij => disjoint_outerLayer_top hij, ?_⟩
  · intro i
    change (outerLayer centres i (s m) r 0).Nonempty
    rw [outerLayer_zero]
    exact Finset.card_pos.mp ((Nat.sub_pos_of_lt (hlev r le_rfl).1).trans_le (hinner i r))
  · intro i j hj
    rw [card_I_eq, card_F_eq]
    have houter : ((A i).L j).card ≤ volume m (s m + 2 * j) := card_outerLayer_le
    exact ((Nat.mul_le_mul_right _ houter).trans (hlev j hj).2).trans (Nat.mul_le_mul_right _ (hinner i j))

end RepairMulti
