import SweepBase
import SweepGrowthTags

/-! Choose the three tag widths in order, while keeping strict slack at every level. -/

namespace Sweep

open RepairPacking Filter
open scoped Topology

noncomputable def specialFraction (l j : ℕ) : ℝ := (specialCount l j : ℝ) / 2 ^ l
noncomputable def ordinaryFraction (l j : ℕ) : ℝ := (ordinaryCount l j : ℝ) / 2 ^ l
noncomputable def advanceFraction (q : ℕ) : ℝ := (↑((2 : ℕ) ^ q - 1) : ℝ) / 2 ^ q
noncomputable def layerFraction (lo hi : ℕ) : ℝ := (lo : ℝ) / hi

private theorem tendsto_advanceFraction : Tendsto advanceFraction atTop (𝓝 1) := by
  have hp : Tendsto (fun q : ℕ => (2 : ℝ) ^ q) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hp)
  rw [sub_zero] at ht
  refine ht.congr fun q => ?_
  have h : 1 ≤ (2 : ℕ) ^ q := one_le_pow₀ (by norm_num)
  simp only [advanceFraction, Nat.cast_sub h, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_div, div_self (by positivity : (2 : ℝ) ^ q ≠ 0)]

structure RoomSlack (r l q lo hi : ℕ) (I F G : ℕ → ℝ) : Prop where
  move : ∀ j ≤ r, I j + specialFraction l j * G j <
    layerFraction lo hi * ordinaryFraction l j * advanceFraction q * F j
  close : ∀ j ≤ r, (J r : ℝ) * specialFraction l j * G j <
    layerFraction lo hi * ordinaryFraction l j * F j

theorem choose_tag_widths (r : ℕ) {I F G : ℕ → ℝ}
    (hIF : ∀ j ≤ r, I j < F j) (hF : ∀ j ≤ r, 0 < F j) :
    ∃ k l q lo hi : ℕ, Sizes r k l q lo hi ∧ 0 < hi ∧ RoomSlack r l q lo hi I F G := by
  have hq : ∀ᶠ q : ℕ in atTop, ∀ j : Fin (r + 1), I j < advanceFraction q * F j :=
    Filter.eventually_all.mpr fun j =>
      ((by simpa only [one_mul] using tendsto_advanceFraction.mul_const (F j) :
          Tendsto (fun q => advanceFraction q * F j) atTop (𝓝 (F j)))).eventually_const_lt
        (hIF j (Nat.le_of_lt_succ j.isLt))
  obtain ⟨q, hq₁, hq₂⟩ := (hq.and (eventually_ge_atTop (1 : ℕ))).exists
  have hl : ∀ᶠ l : ℕ in atTop, ∀ j : Fin (r + 1),
      I j + specialFraction l j * G j < ordinaryFraction l j * advanceFraction q * F j ∧
      (J r : ℝ) * specialFraction l j * G j < ordinaryFraction l j * F j := by
    apply Filter.eventually_all.mpr
    intro j
    have hs : Tendsto (fun l => specialFraction l j) atTop (𝓝 0) := tendsto_special_fraction j
    have ho : Tendsto (fun l => ordinaryFraction l j) atTop (𝓝 1) := tendsto_ordinary_fraction j
    have hm₁ := (hs.mul_const (G j)).const_add (I j)
    have hm₂ := (ho.mul_const (advanceFraction q)).mul_const (F j)
    have hc₁ := (hs.const_mul (J r : ℝ)).mul_const (G j)
    have hc₂ := ho.mul_const (F j)
    simp only [zero_mul, add_zero, one_mul, mul_zero] at hm₁ hm₂ hc₁ hc₂
    exact (hm₁.eventually_lt hm₂ (hq₁ j)).and (hc₁.eventually_lt hc₂ (hF j (Nat.le_of_lt_succ j.isLt)))
  obtain ⟨l, hl₁, hl₂⟩ := (hl.and (eventually_ge_atTop (8 * r + 12))).exists
  let H := 3 * T r q
  let hi (u : ℕ) := (2 * u).choose u
  let lo (u : ℕ) := (2 * u).choose (u - H)
  have hcentral : Tendsto (fun u => layerFraction (lo u) (hi u)) atTop (𝓝 1) :=
    tendsto_central_fraction H
  have hu : ∀ᶠ u : ℕ in atTop, ∀ j : Fin (r + 1),
      I j + specialFraction l j * G j <
        layerFraction (lo u) (hi u) * ordinaryFraction l j * advanceFraction q * F j ∧
      (J r : ℝ) * specialFraction l j * G j <
        layerFraction (lo u) (hi u) * ordinaryFraction l j * F j := by
    apply Filter.eventually_all.mpr
    intro j
    have hm := ((hcentral.mul_const (ordinaryFraction l j)).mul_const (advanceFraction q)).mul_const (F j)
    have hc := (hcentral.mul_const (ordinaryFraction l j)).mul_const (F j)
    simp only [one_mul] at hm hc
    exact (hm.eventually_const_lt (hl₁ j).1).and (hc.eventually_const_lt (hl₁ j).2)
  obtain ⟨u, hu₁, hu₂⟩ := (hu.and (eventually_ge_atTop (5 * T r q))).exists
  refine ⟨2 * u, l, q, lo u, hi u, ⟨by omega, by omega, hq₂, hl₂, ?_⟩,
    Nat.choose_pos (by omega), ⟨?_, ?_⟩⟩
  · intro w hw₁ hw₂
    have hhalf : 2 * u / 2 = u := by omega
    simp only [hhalf] at hw₁ hw₂
    have hle : w ≤ 2 * u := by omega
    have hh := choose_near_middle (k := 2 * u) (H := H) (w := w) (by omega) (by
      simp only [hhalf, H]; omega) (by simpa only [hhalf, H] using hw₂) hle
    simpa only [hhalf, lo, hi] using hh
  · exact fun j hj => (hu₁ ⟨j, Nat.lt_succ_of_le hj⟩).1
  · exact fun j hj => (hu₁ ⟨j, Nat.lt_succ_of_le hj⟩).2

theorem room_of_normalized {m b r k l q lo hi V : ℕ} {a : Data m b}
    (hhi : 0 < hi) (hV : 0 < V)
    (h : RoomSlack r l q lo hi (fun j => ((a.I j).ncard : ℝ) / V)
      (fun j => ((a.F j).ncard : ℝ) / V) (fun j => ((a.G j).ncard : ℝ) / V)) :
    a.Room r k l q lo hi := by
  have hh : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hv : (0 : ℝ) < V := by exact_mod_cast hV
  refine ⟨?_, ?_⟩
  · intro j hj
    let C := ((hi : ℝ) * (2 : ℝ) ^ l * (2 : ℝ) ^ q * (V : ℝ))
    have hC : 0 < C := by dsimp [C]; positivity
    have hm := h.move j hj
    have hleft : (((a.I j).ncard : ℝ) / V + specialFraction l j * (((a.G j).ncard : ℝ) / V)) * C =
        (hi : ℝ) * ((2 : ℝ) ^ l * 2 ^ q * (a.I j).ncard +
          (specialCount l j : ℝ) * 2 ^ q * (a.G j).ncard) := by
      dsimp [C, specialFraction]
      field_simp
      ring
    have hright : (layerFraction lo hi * ordinaryFraction l j * advanceFraction q *
        (((a.F j).ncard : ℝ) / V)) * C =
        (lo : ℝ) * (ordinaryCount l j : ℕ) * (↑((2 : ℕ) ^ q - 1) : ℝ) * (a.F j).ncard := by
      dsimp [C, layerFraction, ordinaryFraction, advanceFraction]
      field_simp
    have hm' := mul_le_mul_of_nonneg_right hm.le hC.le
    rw [hleft, hright] at hm'
    rw [ordinaryCount_eq] at hm'
    exact_mod_cast hm'
  · intro j hj
    let C := ((hi : ℝ) * (2 : ℝ) ^ l * (V : ℝ))
    have hC : 0 < C := by dsimp [C]; positivity
    have hc := h.close j hj
    have hleft : ((J r : ℝ) * specialFraction l j * (((a.G j).ncard : ℝ) / V)) * C =
        (hi : ℝ) * (J r : ℝ) * (specialCount l j : ℝ) * (a.G j).ncard := by
      dsimp [C, specialFraction]
      field_simp
      ring
    have hright : (layerFraction lo hi * ordinaryFraction l j * (((a.F j).ncard : ℝ) / V)) * C =
        (lo : ℝ) * (ordinaryCount l j : ℕ) * (a.F j).ncard := by
      dsimp [C, layerFraction, ordinaryFraction]
      field_simp
    have hc' := mul_le_mul_of_nonneg_right hc.le hC.le
    rw [hleft, hright] at hc'
    rw [ordinaryCount_eq] at hc'
    have h := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (2 : ℝ) ^ q)
    rw [show (hi : ℝ) * (J r : ℝ) * (specialCount l j : ℝ) * (a.G j).ncard * 2 ^ q =
      (hi : ℝ) * (J r : ℝ) * (specialCount l j : ℝ) * 2 ^ q * (a.G j).ncard by ring,
      show (lo : ℝ) * (↑(2 ^ l - specialCount l j : ℕ) : ℝ) * (a.F j).ncard * 2 ^ q =
        (lo : ℝ) * (↑(2 ^ l - specialCount l j : ℕ) : ℝ) * 2 ^ q * (a.F j).ncard by ring] at h
    exact_mod_cast h

end Sweep
