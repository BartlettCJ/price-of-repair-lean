import SweepGrowth

namespace RepairPacking

open Repair Filter Finset
open scoped Topology

private theorem volume_real_pos (m s : ℕ) : 0 < (volume m s : ℝ) := by
  exact_mod_cast (card_pos.mpr ⟨zero, mem_ball.mpr (by simp)⟩ :
    0 < (ball (zero : Word m) s).card)

/-- Lemma 3.1. All `u` up to a fixed bound and all allowed margins
use the same centres and the same error. -/
theorem simultaneous_trimming {p R : ℝ} (hp : 0 < p) (hh : p < 1/2)
    (hR : 0 < R) (hrate : R < sweepRate p) (U Δ : ℕ) :
    ∃ loss : ℕ → ℝ, Tendsto loss atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop,
        ∃ centres : Fin (2 ^ ⌊R * (m : ℝ)⌋₊) → Word m,
          Function.Injective centres ∧
          ∀ i u D, u ≤ U → D ≤ Δ →
            1 - loss m ≤
              ((trimmed centres i (⌊p * (m : ℝ)⌋₊ - u) D).card : ℝ) /
                volume m (⌊p * (m : ℝ)⌋₊ - u) ∧
            ((trimmed centres i (⌊p * (m : ℝ)⌋₊ - u) D).card : ℝ) /
                volume m (⌊p * (m : ℝ)⌋₊ - u) ≤ 1 := by
  let s (m : ℕ) := ⌊p * (m : ℝ)⌋₊
  let N (m : ℕ) := 2 ^ ⌊R * (m : ℝ)⌋₊
  let d (m : ℕ) := integerDeficit m (N m) (s m + Δ)
  let loss (m : ℕ) := (d m : ℝ) / volume m (s m - U)
  have hs := tendsto_nat_floor_mul_div hp.le
  have hlarge : ∀ᶠ m : ℕ in atTop, U ≤ s m := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((U : ℝ) / p)] with m hm
    apply Nat.le_floor
    exact ((div_le_iff₀ hp).mp hm).trans_eq (mul_comm _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : R * Real.log 2 < Real.log 2 + (p * Real.log p + (1 - p) * Real.log (1 - p)) := by
    rw [← sweepRate_mul_log_two]
    exact mul_lt_mul_of_pos_right hrate hlog
  have hratio : Tendsto (fun m : ℕ => (volume m (s m + Δ) : ℝ) / volume m (s m - U))
      atTop (𝓝 (((1-p)/p)^(U+Δ))) := by
    refine (tendsto_volume_add_div hp hh (tendsto_relative_radius_sub hp hs U) (U+Δ)).congr' ?_
    filter_upwards [hlarge] with m hm
    exact congrArg (fun k => (volume m k : ℝ) / volume m (s m - U))
      (show s m - U + (U + Δ) = s m + Δ by omega)
  have ht := (tendsto_integerDeficit_div_volume hp hh hR.le hr
    (tendsto_relative_radius_add hs Δ)).mul hratio
  rw [zero_mul] at ht
  have hloss : Tendsto loss atTop (𝓝 0) := ht.congr fun m =>
    div_mul_div_cancel₀ (volume_real_pos m (s m + Δ)).ne'
  refine ⟨loss, hloss, ?_⟩
  filter_upwards [hloss.eventually_lt_const zero_lt_one] with m hsmall
  obtain ⟨centres, hc⟩ := exists_trimmed_card_bound m (N m) (s m) Δ
  have hbudget : (N m - 1) * (volume m (s m + Δ) * volume m (s m)) ≤ d m * 2 ^ m := by
    refine le_trans ?_ (integerDeficit_covers m (N m) (s m + Δ))
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul (volume_mono (by omega)) (volume_mono (by omega))
  have hdef (i : Fin (N m)) (u D : ℕ) (hD : D ≤ Δ) :
      volume m (s m-u) - (trimmed centres i (s m-u) D).card ≤ d m :=
    Nat.le_of_mul_le_mul_right ((hc i _ _ (Nat.sub_le ..) hD).trans hbudget) (by positivity)
  have hlt : d m < volume m (s m - U) := by
    exact_mod_cast (div_lt_one (volume_real_pos m (s m - U))).mp hsmall
  have hne (i : Fin (N m)) : (trimmed centres i (s m) 0).Nonempty := by
    have h := hdef i 0 0 (Nat.zero_le Δ)
    have hpos := hlt.trans_le (volume_mono (Nat.sub_le (s m) U))
    apply card_pos.mp
    simp only [Nat.sub_zero] at h
    omega
  refine ⟨centres, injective_of_trimmed_nonempty hne, ?_⟩
  intro i u D hu hD
  let V := volume m (s m-u)
  let C := (trimmed centres i (s m-u) D).card
  have hV := volume_real_pos m (s m-u)
  have hCU : C ≤ V := by
    change C ≤ volume m (s m-u)
    rw [← card_ball (centres i)]
    exact card_le_card (trimmed_subset_ball ..)
  have hmV : volume m (s m-U) ≤ V := volume_mono (by omega)
  have hfrac : (d m : ℝ) / V ≤ loss m :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (volume_real_pos _ _) (by exact_mod_cast hmV)
  have hcast : (V : ℝ) - C ≤ d m := by
    rw [← Nat.cast_sub hCU]
    exact_mod_cast hdef i u D hD
  constructor
  · change 1 - loss m ≤ (C : ℝ) / V
    apply (le_div_iff₀ hV).2
    have hb := (div_le_iff₀ hV).mp hfrac
    nlinarith
  · exact (div_le_one hV).mpr (by exact_mod_cast hCU)

end RepairPacking

namespace Sweep

open Filter Finset Repair RepairPacking
open scoped Topology

/-- Lemma 3.2. The denominators are the trimmed supports themselves.
One error tolerance works for every message and every level. -/
theorem eventually_address_margins {b r : ℕ} (_hr : r < b) {a R : ℝ} (ha : 1 < a)
    (hR : 0 < R) (hrate : R < sweepRate (sweepRadius a)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ∃ centres : Fin (2 ^ ⌊R * (m : ℝ)⌋₊) → Word m,
        let s := ⌊sweepRadius a * (m : ℝ)⌋₊
        let d := fun i => fromCentres b centres i s r
        (∀ i, (d i).Valid r) ∧
        (∀ i i', i ≠ i' → Disjoint ((d i).G r) ((d i').G r)) ∧
        ∀ i j, j ≤ r →
          (((d i).I j).ncard : ℝ) / ((d i).S.ncard : ℝ) ≤ W b j a + ε ∧
          |(((d i).F j).ncard : ℝ) / ((d i).S.ncard : ℝ) - (2 : ℝ)^b * a^j / a^r| ≤ ε ∧
          (((d i).G j).ncard : ℝ) / ((d i).S.ncard : ℝ) ≤ (2 : ℝ)^b * a^(r+2*j) + ε := by
  let p := sweepRadius a
  obtain ⟨hp, hh⟩ := sweepRadius_mem ha
  have har := sweepRadius_ratio (show 0 ≤ a by linarith)
  have ha0 : 0 < a := by linarith
  let s (m : ℕ) := ⌊p * (m : ℝ)⌋₊
  obtain ⟨loss, hloss, htrim⟩ := simultaneous_trimming hp hh hR hrate r (8*r)
  have hs := tendsto_nat_floor_mul_div hp.le
  have hsr : ∀ᶠ m : ℕ in atTop, r ≤ s m := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((r : ℝ)/p)] with m hm
    apply Nat.le_floor
    exact ((div_le_iff₀ hp).mp hm).trans_eq (mul_comm _ _)
  have hplus (c : ℕ) : Tendsto (fun m : ℕ => (volume m (s m+c) : ℝ) / volume m (s m))
      atTop (𝓝 (a^c)) := by
    simpa only [har] using tendsto_volume_add_div hp hh hs c
  have hminus (j : ℕ) (hj : j ≤ r) :
      Tendsto (fun m : ℕ => (volume m (s m-(r-j)) : ℝ) / volume m (s m))
        atTop (𝓝 (a^j/a^r)) := by
    have hbase := tendsto_relative_radius_sub hp hs r
    have tend (c : ℕ) := tendsto_volume_add_div hp hh hbase c
    have hd := (tend j).div (tend r) (pow_ne_zero _ (show (1-p)/p ≠ 0 from har.symm ▸ ha0.ne'))
    rw [har] at hd
    refine hd.congr' ?_
    filter_upwards [hsr] with m hm
    change ((volume m (s m-r+j) : ℝ) / volume m (s m-r)) /
      ((volume m (s m-r+r) : ℝ) / volume m (s m-r)) =
        (volume m (s m-(r-j)) : ℝ) / volume m (s m)
    rw [show s m-r+j = s m-(r-j) by omega, Nat.sub_add_cancel hm]
    exact div_div_div_cancel_right₀ (volume_real_pos m (s m-r)).ne' _ _
  let I (j m : ℕ) := (inputBound m b (s m) j : ℝ) / volume m (s m)
  let F (j m : ℕ) := (2 : ℝ)^b * ((volume m (s m-(r-j)) : ℝ) / volume m (s m))
  let G (j m : ℕ) := (2 : ℝ)^b * ((volume m (s m+(r+2*j)) : ℝ) / volume m (s m))
  have hI (j : ℕ) : Tendsto (I j) atTop (𝓝 (W b j a)) := by
    have ht := tendsto_finset_sum (range (j+1)) fun u _ => (hplus (j-u)).const_mul (b.choose u : ℝ)
    refine ht.congr fun m => ?_
    simp only [I, inputBound, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, ← mul_assoc, sum_mul]
  have hF (j : ℕ) (hj : j ≤ r) :
      Tendsto (F j) atTop (𝓝 ((2 : ℝ)^b * a^j/a^r)) := by
    simpa only [F, ← mul_div_assoc] using (hminus j hj).const_mul ((2 : ℝ)^b)
  have hG (j : ℕ) : Tendsto (G j) atTop (𝓝 ((2 : ℝ)^b * a^(r+2*j))) := (hplus _).const_mul _
  have ht : Tendsto (fun m => 1-loss m) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hloss
  have near : ∀ᶠ m in atTop, ∀ j : Fin (r+1),
      I j m / (1-loss m) < W b j a + ε ∧
      (2 : ℝ)^b * a^(j : ℕ)/a^r - ε < F j m * (1-loss m) ∧
      F j m / (1-loss m) < (2 : ℝ)^b * a^(j : ℕ)/a^r + ε ∧
      G j m / (1-loss m) < (2 : ℝ)^b * a^(r+2*j) + ε := by
    apply eventually_all.mpr
    intro j
    have hf := hF j (Nat.le_of_lt_succ j.isLt)
    have uI := (hI j).div ht one_ne_zero
    have lF := hf.mul ht
    have uF := hf.div ht one_ne_zero
    have uG := (hG j).div ht one_ne_zero
    simp only [div_one] at uI uF uG
    simp only [mul_one] at lF
    exact (uI.eventually_lt_const (by linarith)).and ((lF.eventually_const_lt (by linarith)).and
      ((uF.eventually_lt_const (by linarith)).and (uG.eventually_lt_const (by linarith))))
  filter_upwards [htrim, hsr, hloss.eventually_lt_const zero_lt_one, near]
    with m ⟨centres, _, htrimmed⟩ hmr hsmall hnear
  let d := fun i => fromCentres b centres i (s m) r
  have hcore (i : Fin (2 ^ ⌊R * (m : ℝ)⌋₊)) (j : ℕ) (hj : j ≤ r) :
      (1-loss m) ≤ ((core centres i (s m) r j).card : ℝ) /
        volume m (s m-(r-j)) ∧
      ((core centres i (s m) r j).card : ℝ) / volume m (s m-(r-j)) ≤ 1 :=
    htrimmed i (r-j) (6*r+2*(r-j)) (Nat.sub_le ..) (by omega)
  have hS (i) : (core centres i (s m) r r).Nonempty := by
    apply card_pos.mp
    have h := (hcore i r le_rfl).1
    refine Nat.cast_pos.mp ((div_pos_iff_of_pos_right (volume_real_pos m (s m-(r-r)))).mp ?_ : 0 <
      ((core centres i (s m) r r).card : ℝ))
    exact (sub_pos.mpr hsmall).trans_le h
  refine ⟨centres, fun i => fromCentres_valid hmr (hS i),
    fun _ _ h => fromCentres_disjoint h, ?_⟩
  intro i j hj
  let V : ℝ := volume m (s m)
  let C : ℝ := (d i).S.ncard
  have hV : 0 < V := volume_real_pos _ _
  have hC : 0 < C := by
    change 0 < (((core centres i (s m) r r : Set (Word m)).ncard) : ℝ)
    rw [Set.ncard_coe_Finset]
    exact_mod_cast card_pos.mpr (hS i)
  have hCV : 1-loss m ≤ C/V ∧ C/V ≤ 1 := by
    simpa only [C, V, d, fromCentres, Set.ncard_coe_Finset, Nat.sub_self, Nat.sub_zero] using
      hcore i r le_rfl
  have div_bound {x B : ℝ} (hx : 0 ≤ x) (hB : x / V ≤ B) : x/C ≤ B / (1-loss m) := by
    rw [← div_div_div_cancel_right₀ hV.ne' x C]
    exact (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hsmall) hCV.1).trans
      (div_le_div_of_nonneg_right hB (sub_nonneg.mpr hsmall.le))
  have hI' : (((d i).I j).ncard : ℝ) / V ≤ I j m :=
    div_le_div_of_nonneg_right (by exact_mod_cast fromCentres_input_card) hV.le
  have hG' : (((d i).G j).ncard : ℝ) / V ≤ G j m := by
    dsimp only [G]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast fromCentres_outer_card) hV.le
  have hF' : F j m * (1-loss m) ≤ (((d i).F j).ncard : ℝ) / V ∧
      (((d i).F j).ncard : ℝ) / V ≤ F j m := by
    let Z : ℝ := volume m (s m-(r-j))
    let B : ℝ := (core centres i (s m) r j).card
    have hz : 0 < Z := volume_real_pos _ _
    have ⟨lo, hi⟩ := hcore i j hj
    have lo' : (1-loss m) * Z ≤ B := (le_div_iff₀ hz).mp lo
    have hi' : B ≤ Z := (div_le_one hz).mp hi
    change F j m * (1-loss m) ≤ _ ∧ _ ≤ F j m
    rw [show (d i).F j = (fromCentres b centres i (s m) r).F j by rfl, fromCentres_output_card,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    change (2 : ℝ)^b * (Z/V) * (1-loss m) ≤ (2 : ℝ)^b * B / V ∧
      (2 : ℝ)^b * B / V ≤ (2 : ℝ)^b * (Z/V)
    constructor
    · have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lo' (by positivity :
        0 ≤ (2 : ℝ)^b)) hV.le
      convert hb using 1
      ring
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (by positivity)) hV.le
  have hx : C ≤ V := (div_le_one hV).mp hCV.2
  obtain ⟨hi, hflo, hfhi, hg⟩ := hnear ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨(div_bound (by positivity) hI').trans hi.le, ?_,
    (div_bound (by positivity) hG').trans hg.le⟩
  change |(((d i).F j).ncard : ℝ) / C - (2 : ℝ)^b * a^j/a^r| ≤ ε
  apply abs_le.mpr
  constructor
  · have hf := hF'.1.trans (div_le_div_of_nonneg_left (by positivity) hC hx)
    linarith only [hf, hflo]
  · have hf := (div_bound (by positivity) hF'.2).trans hfhi.le
    linarith only [hf]

end Sweep
