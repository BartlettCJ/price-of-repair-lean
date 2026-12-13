import SweepUpperBase
import SweepUpperCount
import GrowthSlotsLoss

namespace Repair

open Filter Finset
open scoped Topology

private theorem iso_volume_eq (d k : ℕ) :
    RepairIso.volume d (k+1) = RepairPacking.volume d k := by
  rw [RepairIso.volume_eq_sum, RepairPacking.volume_eq_sum_choose]

theorem sweep_volume_pos (d k : ℕ) : 0 < RepairPacking.volume d k := by
  exact card_pos.mpr ⟨RepairPacking.zero, RepairPacking.mem_ball.mpr (by simp)⟩

private theorem iso_subset_neighbourhood {d : ℕ} (A : Finset (RepairIso.Cube d)) :
    RepairIso.neighborhood A ⊆ RepairPacking.neighbourhood A 1 := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := RepairIso.mem_neighborhood.mp hy
  refine RepairPacking.mem_neighbourhood.mpr ⟨x,hx,?_⟩
  rcases hxy with rfl | ⟨i,hi⟩
  · simp
  · unfold RepairPacking.dist
    calc
      _ ≤ ({i} : Finset (Fin d)).card := card_le_card (fun j hj => by
        rw [mem_singleton]
        by_contra hne
        exact (mem_filter.mp hj).2 (hi j hne).symm)
      _ = 1 := card_singleton _

/-- The profile bound scales linearly below any ball volume whose next
layer gives the requested expansion factor. -/
private theorem neighborhood_scaled {d k : ℕ} {a : ℚ} (hk : k ≤ d)
    (hscale : a * RepairPacking.volume d k ≤ (RepairPacking.volume d (k+1) : ℚ))
    (A : Finset (RepairIso.Cube d)) (hA : A.card ≤ RepairPacking.volume d k) :
    a * A.card ≤ ((RepairIso.neighborhood A).card : ℚ) := by
  let v : ℚ := RepairPacking.volume d k
  have hv : 0 < v := by dsimp [v]; exact_mod_cast sweep_volume_pos d k
  let t : ℚ := A.card/v
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hv.le
  have ht' : t ≤ 1 := (div_le_one hv).mpr (by dsimp [v]; exact_mod_cast hA)
  have htv : t*v = A.card := div_mul_cancel₀ _ hv.ne'
  have hp := RepairIso.profile_concave d (u := 0) (v := v) ht ht'
  have hvol : RepairIso.profile d v = (RepairPacking.volume d (k+1) : ℚ) := by
    have h := RepairIso.profile_volume d (k+1) (by omega) (by omega)
    rw [iso_volume_eq d k, iso_volume_eq d (k+1)] at h
    exact h
  rw [RepairIso.profile_zero, hvol] at hp
  simp only [RepairIso.mix, mul_zero, zero_add, htv] at hp
  calc
    a*A.card = t*(a*v) := by rw [← htv]; ring
    _ ≤ t*RepairPacking.volume d (k+1) := mul_le_mul_of_nonneg_left hscale ht
    _ ≤ _ := hp.trans (RepairIso.neighborhood_profile d A)

/-- Iterating the one-step inequality up to a larger volume cutoff gives
the growth factor for all radii up to `r`. -/
private theorem neighbourhood_scaled {d k r : ℕ} {a : ℚ} (ha : 1 ≤ a)
    (hk : k+r ≤ d)
    (hscale : a * RepairPacking.volume d (k+r) ≤ (RepairPacking.volume d (k+r+1) : ℚ))
    (hcap : a^r * RepairPacking.volume d k ≤ (RepairPacking.volume d (k+r) : ℚ))
    {A : Finset (RepairIso.Cube d)} (hA : A.card ≤ RepairPacking.volume d k) :
    ∀ j ≤ r, a^j * A.card ≤ ((RepairPacking.neighbourhood A j).card : ℚ) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa using (show (A.card : ℚ) ≤ ((RepairPacking.neighbourhood A 0).card : ℚ) by
      exact_mod_cast card_le_card (RepairPacking.subset_neighbourhood (t := 0)))
  | succ j ih =>
    intro hj
    let B := RepairPacking.neighbourhood A j
    let C := RepairPacking.neighbourhood A (j+1)
    have hBC : B ⊆ C := by
      intro x hx
      obtain ⟨y, hy, h⟩ := RepairPacking.mem_neighbourhood.mp hx
      exact RepairPacking.mem_neighbourhood.mpr ⟨y, hy, h.trans (Nat.le_succ _)⟩
    have hC : RepairIso.neighborhood B ⊆ C := by
      exact (iso_subset_neighbourhood B).trans RepairPacking.neighbourhood_neighbourhood_subset
    have ha₀ : 0 ≤ a := zero_le_one.trans ha
    by_cases hB : B.card ≤ RepairPacking.volume d (k+r)
    · have hstep := neighborhood_scaled hk hscale B hB
      have hC' : ((RepairIso.neighborhood B).card : ℚ) ≤ C.card := by exact_mod_cast card_le_card hC
      have hj' : j ≤ r := by omega
      calc
        a^(j+1)*A.card = a*(a^j*A.card) := by rw [pow_succ']; ring
        _ ≤ a*B.card := mul_le_mul_of_nonneg_left (ih hj') ha₀
        _ ≤ _ := hstep.trans hC'
    · have hB' : (RepairPacking.volume d (k+r) : ℚ) ≤ B.card := by
        exact_mod_cast (le_of_lt (lt_of_not_ge hB))
      have hC' : (B.card : ℚ) ≤ C.card := by exact_mod_cast card_le_card hBC
      have hA' : (A.card : ℚ) ≤ RepairPacking.volume d k := by exact_mod_cast hA
      calc
        a^(j+1)*A.card ≤ a^r*A.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hj) (Nat.cast_nonneg _)
        _ ≤ a^r*RepairPacking.volume d k := mul_le_mul_of_nonneg_left hA' (pow_nonneg ha₀ _)
        _ ≤ _ := hcap.trans (hB'.trans hC')

/-- Every nonempty support with at most the ball cutoff volume has more
than one flags-register's worth of distinct first-cut successors per word. -/
theorem eventually_sweep_expansion {b r : ℕ} {a : ℚ} {p : ℝ}
    (hr : 0 < r) (ha : 1 < a) (hp : 0 < p) (hh : p < 1/2)
    (hdom : (a : ℝ) < (1-p)/p) (hW : (2 : ℝ)^b < W b r a) :
    ∀ᶠ d : ℕ in atTop, ∀ A : Finset (RepairIso.Cube d), A.Nonempty →
      A.card ≤ RepairPacking.volume d ⌊p*d⌋₊ → 2^b * A.card <
        ∑ i ∈ range (r+1), b.choose i * (RepairPacking.neighbourhood A (r-i)).card := by
  let k (d : ℕ) := ⌊p*d⌋₊
  have hk := RepairPacking.tendsto_nat_floor_mul_div hp.le
  have hkr := RepairPacking.tendsto_relative_radius_add hk r
  have hs := RepairPacking.tendsto_volume_succ_div hp hh hkr
  have hcap := RepairPacking.tendsto_volume_add_div hp hh hk r
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hcp := pow_lt_pow_left₀ hdom (show 0 ≤ (a : ℝ) by linarith) hr.ne'
  filter_upwards [hs.eventually_const_lt hdom, hcap.eventually_const_lt hcp,
    hkr.eventually_lt_const (show p < 1 by linarith), eventually_gt_atTop (0 : ℕ)]
    with d hstep hlarge hk' hd
  change (a : ℝ) < (RepairPacking.volume d (k d+r+1) : ℝ) / RepairPacking.volume d (k d+r) at hstep
  change (a : ℝ)^r < (RepairPacking.volume d (k d+r) : ℝ) / RepairPacking.volume d (k d) at hlarge
  change (↑(k d+r) : ℝ) / d < 1 at hk'
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hkd : k d + r ≤ d := by
    have h := ((div_lt_one hd').mp hk').le
    exact_mod_cast h
  have hstep₀ : 0 < (RepairPacking.volume d (k d+r) : ℝ) := by exact_mod_cast sweep_volume_pos d _
  have hlarge₀ : 0 < (RepairPacking.volume d (k d) : ℝ) := by exact_mod_cast sweep_volume_pos d _
  have hstep' : a * RepairPacking.volume d (k d+r) ≤ (RepairPacking.volume d (k d+r+1) : ℚ) := by
    exact_mod_cast ((lt_div_iff₀ hstep₀).mp hstep).le
  have hlarge' : a^r * RepairPacking.volume d (k d) ≤ (RepairPacking.volume d (k d+r) : ℚ) := by
    exact_mod_cast ((lt_div_iff₀ hlarge₀).mp hlarge).le
  intro A hA hAV
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hpart (i : ℕ) : (a : ℝ)^(r-i)*A.card ≤ ((RepairPacking.neighbourhood A (r-i)).card : ℝ) := by
    exact_mod_cast neighbourhood_scaled ha.le hkd hstep' hlarge' hAV (r-i) (Nat.sub_le r i)
  have hlt : (2 : ℝ)^b * A.card <
      ∑ i ∈ range (r+1), (b.choose i : ℝ) * ((RepairPacking.neighbourhood A (r-i)).card : ℝ) := by
    calc
      _ < W b r a * A.card := mul_lt_mul_of_pos_right hW hcard
      _ = ∑ i ∈ range (r+1), (b.choose i : ℝ) * ((a : ℝ)^(r-i)*A.card) := by
        rw [W, sum_mul]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpart i) (Nat.cast_nonneg _)
  exact_mod_cast hlt

/-- Finite uniform neighbourhood bound used in the first-cut converse. -/
theorem neighbourhood_scaled_up_to {d k r : ℕ} {a : ℚ} (ha : 1 ≤ a)
    (hk : k+r ≤ d)
    (hscale : a * RepairPacking.volume d (k+r) ≤ (RepairPacking.volume d (k+r+1) : ℚ))
    (hcap : a^r * RepairPacking.volume d k ≤ (RepairPacking.volume d (k+r) : ℚ))
    {A : Finset (RepairIso.Cube d)} (hA : A.card ≤ RepairPacking.volume d k) (j : ℕ)
    (hj : j ≤ r) : a^j * A.card ≤ ((RepairPacking.neighbourhood A j).card : ℚ) :=
  neighbourhood_scaled ha hk hscale hcap hA j hj

end Repair
