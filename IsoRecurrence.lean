import IsoProfile

namespace RepairIso

/-- Moving the two arguments closer together, with sum preserved, increases
the sum of their concave profiles. -/
private theorem profile_rebalance (n : ℕ) {a b c d : ℚ} (hda : d ≤ a) (hac : a ≤ c)
    (hs : a+b = c+d) : profile n c + profile n d ≤ profile n a + profile n b := by
  by_cases h : d = c
  · have ha : a = c := by linarith
    have hb : b = d := by linarith
    simp [ha, hb]
  have hp : 0 < c-d := sub_pos.mpr (lt_of_le_of_ne (hda.trans hac) h)
  let t := (a-d)/(c-d)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hda) hp.le
  have ht' : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have htd : t*(c-d) = a-d := div_mul_cancel₀ _ hp.ne'
  have ha : a = mix t d c := by
    unfold mix
    linarith only [htd]
  have hb : b = mix t c d := by
    unfold mix at ha ⊢
    linarith only [ha, hs]
  have h1 := profile_concave n (u := d) (v := c) ht ht'
  have h2 := profile_concave n (u := c) (v := d) ht ht'
  rw [← ha] at h1
  rw [← hb] at h2
  unfold mix at h1 h2
  linarith only [h1, h2]

private theorem profile_split_ordered (n a b : ℕ) (hab : b ≤ a)
    (ha : a ≤ 2^n) (hb : b ≤ 2^n) :
    profile (n+1) ((a : ℚ) + b) ≤ profile n a + max (profile n b) (a : ℚ) := by
  by_cases hSmall : a + b ≤ n + 2
  · by_cases hzero : a = 0
    · have hbzero : b = 0 := by omega
      simp [hzero, hbzero]
    have ha1 : (1 : ℚ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
    have hs1 : (1 : ℚ) ≤ (a : ℚ) + b := ha1.trans (le_add_of_nonneg_right (by positivity))
    have hsu : (a : ℚ) + b ≤ (n : ℚ) + 2 := by exact_mod_cast hSmall
    have hProfile := profile_firstLayer_succ n hs1 hsu
    rw [hProfile]
    by_cases hbzero : b = 0
    · have hmax := le_max_right (profile n b) (a : ℚ)
      by_cases hale : a ≤ n+1
      · have hbase := profile_firstLayer_lower n ha1 (by exact_mod_cast hale)
        simp only [hbzero, Nat.cast_zero, add_zero] at hmax ⊢
        nlinarith only [hbase, hmax, ha1]
      · -- At the last point, use monotonicity beyond the lower-dimensional first layer.
        have hEq : a = n+2 := by omega
        have hBound : (n : ℚ)+1 ≤ a := by exact_mod_cast (show n+1 ≤ a by omega)
        have hMono := profile_mono n hBound
        have hBase := profile_firstLayer_lower n (x := (n : ℚ)+1) (by linarith [Nat.cast_nonneg (α := ℚ) n]) le_rfl
        have hShift : (a : ℚ) = (n : ℚ)+2 := by exact_mod_cast hEq
        simp only [hbzero, Nat.cast_zero, add_zero] at hmax ⊢
        rw [hShift] at hMono hmax ⊢
        nlinarith only [hMono, hBase, hmax]
    · have hb1 : (1 : ℚ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hbzero
      let c : ℚ := (a : ℚ)+b-1
      have hca : (a : ℚ) ≤ c := by dsimp [c]; linarith
      have hcu : c ≤ (n : ℚ)+1 := by dsimp [c]; linarith
      have hcl : 1 ≤ c := ha1.trans hca
      have hLower := profile_firstLayer_lower n hcl hcu
      have hAtOne := profile_volume n 1 (by decide) (by omega)
      simp only [volume_one, show (1:ℕ)+1 = 2 from rfl, volume_two, Nat.cast_one, Nat.cast_add] at hAtOne
      have hRebalance := profile_rebalance n (b := b) ha1 hca (d := 1)
        (by dsimp [c]; ring)
      have hmax := le_max_left (profile n b) (a : ℚ)
      dsimp [c] at hLower hRebalance
      nlinarith only [hAtOne, hLower, hRebalance, hmax, hsu]
  · have hvol : (a : ℚ) + b ≤ volume (n+1) (n+1+1) := by
      rw [volume_full, pow_succ]
      exact_mod_cast (show a+b ≤ 2^n*2 by omega)
    obtain ⟨r, hr, t, ⟨ht, ht'⟩, hs⟩ := exists_mix_volume (n+1) (n+1) (by positivity) hvol
    have hr2 : 2 ≤ r := by
      by_contra h
      have hrle : r+1 ≤ 2 := Nat.lt_of_not_ge h
      have hvol' : (volume (n+1) (r+1) : ℚ) ≤ (n : ℚ)+2 := by
        have hl := volume_mono (n+1) hrle
        rw [volume_two] at hl
        exact_mod_cast hl
      have hl : (volume (n+1) r : ℚ) ≤ volume (n+1) (r+1) := by
        exact_mod_cast volume_mono (n+1) (Nat.le_succ r)
      have hab' : (n : ℚ)+2 < (a : ℚ)+b := by exact_mod_cast (Nat.lt_of_not_ge hSmall)
      unfold mix at hs
      nlinarith only [hs, hvol', hab', mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hl)]
    obtain ⟨i, rfl⟩ : ∃ i, r = i+2 := ⟨r-2, by omega⟩
    let c := mix t (volume n (i+2)) (volume n (i+3))
    let d := mix t (volume n (i+1)) (volume n (i+2))
    have hc : profile n d = c := profile_mix_volume n (i+1) (by omega) (by omega) ht ht'
    have hsum : (a : ℚ)+b = c+d := by
      rw [hs, volume_pascal n (i+1), volume_pascal n (i+2)]
      push_cast
      unfold c d mix
      ring
    have htarget : profile (n+1) ((a : ℚ)+b) = profile n c+c := by
      unfold c
      rw [hs, profile_mix_volume (n+1) (i+2) (by omega) (by omega) ht ht',
        profile_mix_volume n (i+2) (by omega) (by omega) ht ht',
        volume_pascal n (i+2), volume_pascal n (i+3)]
      push_cast
      unfold mix
      ring
    rw [htarget]
    by_cases hca : c ≤ (a : ℚ)
    · exact add_le_add (profile_mono n hca) (hca.trans (le_max_right ..))
    · have hda : d ≤ (a : ℚ) := by
        have hab' : (b : ℚ) ≤ a := by exact_mod_cast hab
        linarith only [hsum, hab', lt_of_not_ge hca]
      have hbound := profile_rebalance n hda (le_of_not_ge hca) hsum
      calc
        _ = profile n c + profile n d := by rw [hc]
        _ ≤ _ := hbound.trans (add_le_add_left (le_max_left ..) _)

theorem profile_split (n a b : ℕ) (ha : a ≤ 2^n) (hb : b ≤ 2^n) :
    profile (n+1) ((a : ℚ)+b) ≤ max (profile n a) (b : ℚ) + max (profile n b) (a : ℚ) := by
  rcases le_total b a with h | h
  · exact (profile_split_ordered n a b h ha hb).trans (add_le_add_right (le_max_left ..) _)
  · rw [add_comm (a : ℚ), add_comm (max (profile n a) (b : ℚ))]
    exact (profile_split_ordered n b a h hb ha).trans (add_le_add_right (le_max_left ..) _)

end RepairIso
