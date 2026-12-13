import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RepairIso

/-- The first `r` weight layers, so a radius-`k` ball has size `volume n (k+1)`. -/
def volume (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => volume n r + n.choose r

theorem volume_eq_sum (n r : ℕ) : volume n r = ∑ i ∈ Finset.range r, n.choose i := by
  induction r with
  | zero => simp [volume]
  | succ r ih => rw [volume, Finset.sum_range_succ, ih]

@[simp] theorem volume_one (n : ℕ) : volume n 1 = 1 := by simp [volume]
@[simp] theorem volume_two (n : ℕ) : volume n 2 = n + 1 := by
  simp [volume, Nat.add_comm]

theorem volume_full (n : ℕ) : volume n (n + 1) = 2 ^ n := by
  rw [volume_eq_sum, Nat.sum_range_choose]

theorem volume_mono (n : ℕ) : Monotone (volume n) :=
  monotone_nat_of_le_succ fun r => Nat.le_add_right (volume n r) (n.choose r)

theorem volume_pascal (n r : ℕ) :
    volume (n + 1) (r + 1) = volume n (r + 1) + volume n r := by
  induction r with
  | zero => simp [volume]
  | succ r ih =>
    change volume (n+1) (r+1+1) = volume n (r+1+1) + volume n (r+1)
    calc
      _ = volume (n+1) (r+1) + (n+1).choose (r+1) := rfl
      _ = (volume n (r+1) + volume n r) + (n.choose r + n.choose (r+1)) := by
        rw [ih, Nat.choose_succ_succ]
      _ = volume n (r+1+1) + volume n (r+1) := by
        change _ = (volume n (r+1) + n.choose (r+1)) + (volume n r + n.choose r)
        ac_rfl

/-- Slope of the neighbourhood profile over the layer of weight `r`. -/
private def gradient (n : ℕ) : ℕ → ℚ
  | 0 => n + 1
  | r + 1 => max (((n : ℚ) + 1) / ((r : ℚ) + 2) - 1) 0

private theorem gradient_nonneg (n r : ℕ) : 0 ≤ gradient n r := by
  cases r with
  | zero => unfold gradient; positivity
  | succ r => simp [gradient]

private theorem gradient_antitone (n : ℕ) : Antitone (gradient n) := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [gradient, max_le_iff]
      constructor
      · apply sub_le_iff_le_add.mpr
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) j]
      · positivity
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have h : (i : ℚ) ≤ j := by exact_mod_cast Nat.le_of_succ_le_succ hij
      simp only [gradient]
      apply max_le_max_right
      apply sub_le_sub_right
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

private theorem gradient_step (n r : ℕ) (hr : 0 < r) :
    gradient n r * (n.choose r : ℚ) = (n.choose (r + 1) : ℚ) := by
  cases r with
  | zero => omega
  | succ r =>
    by_cases h : r + 1 ≤ n
    · have hn : (r : ℚ) + 1 ≤ n := by exact_mod_cast h
      have hd : (0 : ℚ) < (r : ℚ) + 2 := by positivity
      have hm : 0 ≤ ((n : ℚ) + 1) / ((r : ℚ) + 2) - 1 := by
        apply sub_nonneg.mpr
        apply (le_div_iff₀ hd).mpr
        linarith
      have hs : ((n - (r + 1) : ℕ) : ℚ) = (n : ℚ) - ((r : ℚ) + 1) := by
        rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
      have he := Nat.choose_succ_right_eq n (r+1)
      have he' : ((n.choose ((r + 1) + 1) : ℚ)) * ((r : ℚ) + 2) =
          (n.choose (r + 1) : ℚ) * ((n : ℚ) - ((r : ℚ) + 1)) := by
        have hh := congrArg (fun k : ℕ => (k : ℚ)) he
        push_cast at hh
        rw [hs] at hh
        linarith
      rw [gradient, max_eq_left hm]
      field_simp
      linarith
    · have hz : n.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hz' : n.choose (r + 1 + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hz, hz']

private def height (n r : ℕ) : ℕ := if r = 0 then 0 else volume n (r+1)

/-- The affine line through two successive volume/expanded-volume pairs. -/
private def profileLine (n r : ℕ) (x : ℚ) : ℚ :=
  height n r + gradient n r * (x - volume n r)

private theorem profileLine_right (n r : ℕ) :
    profileLine n r (volume n (r+1)) = volume n (r+2) := by
  cases r with
  | zero => simp [profileLine, height, gradient, volume, add_comm]
  | succ r =>
    simp only [profileLine]
    rw [show (volume n (r+1+1) : ℚ) - volume n (r+1) = n.choose (r+1) by simp [volume]]
    rw [gradient_step _ _ (by omega)]
    simp [height, volume, Nat.succ_eq_add_one]

private theorem profileLine_step (n r : ℕ) (x : ℚ) :
    profileLine n (r+1) x - profileLine n r x =
      (gradient n (r+1) - gradient n r) * (x - volume n (r+1)) := by
  have hpoint := profileLine_right n r
  have hheight : height n (r+1) = volume n (r+2) := by simp [height]
  unfold profileLine at hpoint ⊢
  rw [hheight]
  linarith only [hpoint]

private theorem line_min_on_layer (n r i : ℕ) {x : ℚ}
    (hl : volume n r ≤ x) (hu : x ≤ volume n (r+1)) :
    profileLine n r x ≤ profileLine n i x := by
  have high (j : ℕ) (hj : r ≤ j) : profileLine n j x ≤ profileLine n (j+1) x := by
    have hvol : (volume n (r+1) : ℚ) ≤ volume n (j+1) := by
      exact_mod_cast volume_mono n (Nat.succ_le_succ hj)
    have hp := mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (gradient_antitone n (Nat.le_succ j)))
      (sub_nonpos.mpr (hu.trans hvol))
    rw [← profileLine_step n j x] at hp
    exact sub_nonneg.mp hp
  have low (j : ℕ) (hj : j < r) : profileLine n (j+1) x ≤ profileLine n j x := by
    have hvol : (volume n (j+1) : ℚ) ≤ volume n r := by
      exact_mod_cast volume_mono n hj
    have hp := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (gradient_antitone n (Nat.le_succ j)))
      (sub_nonneg.mpr (hvol.trans hl))
    rw [← profileLine_step n j x] at hp
    exact sub_nonpos.mp hp
  rcases le_total r i with h | h
  · induction i, h using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ih.trans (high j hj)
  · exact Nat.decreasingInduction' (fun j hj _ ih => ih.trans (low j hj)) h le_rfl

private theorem range_nonempty (n : ℕ) : (Finset.range (n+2)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- The concave, piecewise affine lower bound on vertex-neighbourhood size. -/
def profile (n : ℕ) (x : ℚ) : ℚ :=
  (Finset.range (n+2)).inf' (range_nonempty n) (fun r => profileLine n r x)

theorem profile_on_layer (n r : ℕ) (hr : r ≤ n+1) {x : ℚ}
    (hl : volume n r ≤ x) (hu : x ≤ volume n (r+1)) :
    profile n x = profileLine n r x := by
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
  · exact Finset.le_inf' _ _ fun i _ => line_min_on_layer n r i hl hu

theorem profile_volume (n r : ℕ) (hpos : r ≠ 0) (hr : r ≤ n+1) :
    profile n (volume n r) = volume n (r+1) := by
  have hm : (volume n r : ℚ) ≤ volume n (r+1) := by
    exact_mod_cast volume_mono n (Nat.le_succ r)
  rw [profile_on_layer n r hr le_rfl hm]
  simp [profileLine, height, hpos]

@[simp] theorem profile_zero (n : ℕ) : profile n 0 = 0 := by
  rw [profile_on_layer n 0 (by omega) (by simp [volume]) (by simp)]
  simp [profileLine, height, volume]

theorem profile_mono (n : ℕ) : Monotone (profile n) := by
  intro x y h
  apply Finset.le_inf' _ _
  intro r hr
  apply (Finset.inf'_le _ hr).trans
  unfold profileLine
  gcongr
  exact gradient_nonneg n r

/-- Interpolation, with weight `t` on the upper endpoint. -/
def mix (t u v : ℚ) : ℚ := (1-t)*u + t*v

theorem profile_concave (n : ℕ) {t u v : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mix t (profile n u) (profile n v) ≤ profile n (mix t u v) := by
  apply Finset.le_inf' _ _
  intro i hi
  have hu : profile n u ≤ profileLine n i u := Finset.inf'_le _ hi
  have hv : profile n v ≤ profileLine n i v := Finset.inf'_le _ hi
  calc
    _ ≤ mix t (profileLine n i u) (profileLine n i v) := by
      unfold mix
      exact add_le_add (mul_le_mul_of_nonneg_left hu (by linarith))
        (mul_le_mul_of_nonneg_left hv ht)
    _ = _ := by unfold mix profileLine; ring

theorem exists_mix_volume (n r : ℕ) {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ volume n (r+1)) :
    ∃ i ≤ r, ∃ t ∈ Set.Icc (0 : ℚ) 1, x = mix t (volume n i) (volume n (i+1)) := by
  have onInterval (i : ℕ) (hl : volume n i ≤ x) (hu : x ≤ volume n (i+1)) :
      ∃ t ∈ Set.Icc (0 : ℚ) 1, x = mix t (volume n i) (volume n (i+1)) := by
    let a : ℚ := volume n i
    let b : ℚ := volume n (i+1)
    by_cases hab : a = b
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      change x = mix 0 a b
      change a ≤ x at hl
      change x ≤ b at hu
      unfold mix
      linarith
    have hp : 0 < b-a := by
      change a ≤ x at hl
      change x ≤ b at hu
      exact sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) hab)
    refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr hl) hp.le, (div_le_iff₀ hp).mpr ?_⟩, ?_⟩
    · simpa using sub_le_sub_right hu (volume n i : ℚ)
    · change x = mix ((x-a)/(b-a)) a b
      unfold mix
      field_simp
      ring
  induction r with
  | zero => exact ⟨0, le_rfl, onInterval 0 hx hx'⟩
  | succ r ih =>
    by_cases h : x ≤ (volume n (r+1) : ℚ)
    · obtain ⟨i, hi, hr⟩ := ih h
      exact ⟨i, by omega, hr⟩
    · exact ⟨r+1, le_rfl, onInterval (r+1) (le_of_not_ge h) hx'⟩

theorem profile_mix_volume (n r : ℕ) (hpos : r ≠ 0) (hr : r ≤ n+1)
    {t : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    profile n (mix t (volume n r) (volume n (r+1))) =
      mix t (volume n (r+1)) (volume n (r+2)) := by
  have hm : (volume n r : ℚ) ≤ volume n (r+1) := by
    exact_mod_cast volume_mono n (Nat.le_succ r)
  rw [profile_on_layer n r hr (by unfold mix; nlinarith [(mul_nonneg ht (sub_nonneg.mpr hm))])
    (by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hm)])]
  have hleft : profileLine n r (volume n r) = volume n (r+1) := by
    simp [profileLine, height, hpos]
  calc
    _ = mix t (profileLine n r (volume n r)) (profileLine n r (volume n (r+1))) := by
      unfold mix profileLine
      ring
    _ = _ := by rw [hleft, profileLine_right]

private theorem gradient_one (n : ℕ) : gradient n 1 = max (((n : ℚ)-1)/2) 0 := by
  simp only [gradient, Nat.cast_zero, zero_add]
  congr 1
  ring

theorem profile_firstLayer_lower (n : ℕ) {x : ℚ} (hl : 1 ≤ x) (hu : x ≤ (n : ℚ)+1) :
    (n : ℚ)+1 + (((n : ℚ)-1)/2)*(x-1) ≤ profile n x := by
  rw [profile_on_layer n 1 (by omega) (by simpa using hl) (by simpa using hu)]
  simp only [profileLine, height, Nat.one_ne_zero, if_false, volume_one, show (1:ℕ)+1 = 2 from rfl, volume_two,
    Nat.cast_one, Nat.cast_add, gradient_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left ..) (sub_nonneg.mpr hl)) _

theorem profile_firstLayer_succ (n : ℕ) {x : ℚ} (hl : 1 ≤ x) (hu : x ≤ (n : ℚ)+2) :
    profile (n+1) x = (n : ℚ)+2 + (n/2)*(x-1) := by
  have hu' : x ≤ (volume (n+1) 2 : ℚ) := by
    simp only [volume_two, Nat.cast_add, Nat.cast_one]
    linarith
  rw [profile_on_layer (n+1) 1 (by omega) (by simpa using hl) hu']
  simp only [profileLine, height, Nat.one_ne_zero, if_false, volume_one, show (1:ℕ)+1 = 2 from rfl, volume_two,
    Nat.cast_one, Nat.cast_add, gradient_one]
  have hn : 0 ≤ (n : ℚ)/2 := div_nonneg (Nat.cast_nonneg n) (by decide)
  rw [show ((n : ℚ)+1-1)/2 = (n : ℚ)/2 by ring, max_eq_left hn]
  ring

private theorem choose_gt_twice (n i : ℕ) (hi : 3*i+2 < n) :
    2 * n.choose i < n.choose (i+1) := by
  apply Nat.lt_of_mul_lt_mul_right (a := i+1)
  calc
    2 * n.choose i * (i+1) = n.choose i * (2*(i+1)) := by ring
    _ < n.choose i * (n-i) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    _ = n.choose (i+1) * (i+1) := (Nat.choose_succ_right_eq n i).symm

private theorem volume_gt_twice (n k : ℕ) (hk : 3*k+2 < n) :
    2 * volume n (k+1) < volume n (k+2) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have h := ih (by omega)
    have ht : 2 * n.choose (k+1) < n.choose (k+2) := choose_gt_twice n (k+1) hk
    change 2 * volume n (k+1+1) < volume n (k+1+2)
    change 2 * (volume n (k+1) + n.choose (k+1)) <
      volume n (k+2) + n.choose (k+2)
    omega

theorem profile_gt_twice (n k : ℕ) (hk : 3*k+2 < n) {x : ℚ} (hx : 0 < x)
    (hu : x ≤ volume n (k+1)) : 2*x < profile n x := by
  let v : ℚ := volume n (k+1)
  have hv : 0 < v := hx.trans_le hu
  let t := x/v
  have ht : 0 < t := div_pos hx hv
  have ht' : t ≤ 1 := (div_le_iff₀ hv).mpr (by simpa using hu)
  have hxt : t*v = x := div_mul_cancel₀ x hv.ne'
  have hm : mix t 0 v = x := by simp [mix, hxt]
  have hc := profile_concave n (u := 0) (v := v) ht.le ht'
  rw [hm, profile_zero] at hc
  have htop : profile n v = volume n (k+2) := profile_volume n (k+1) (by omega) (by omega)
  rw [htop] at hc
  have hv' : 2*v < (volume n (k+2) : ℚ) := by
    dsimp [v]
    exact_mod_cast volume_gt_twice n k hk
  have hp := mul_lt_mul_of_pos_left hv' ht
  unfold mix at hc
  nlinarith only [hp, hxt, hc]

end RepairIso
